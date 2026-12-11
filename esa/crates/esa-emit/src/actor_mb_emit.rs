//! G5 mailbox emission: round functions, mb sends/replies, main-side
//! receive scans, and the mailbox helper functions (see actor_mb.rs
//! for the analysis pass and the subset rules).
use crate::actor_mb::contains_call;
use crate::expr::VEnv;
use crate::{ node_children, Translator, Writer };
use esa_ast::{ Code, FnKey, Node, Refusal, Ty, Val, Value };
use std::collections::HashSet;

impl Translator {
    /// Emit the mailbox structs + helper functions (only when the
    /// module uses mailbox features). Must match sim/actor_sim.sla.
    pub fn emit_mb_helpers(&self, out: &mut Writer) {
        out.w("// G5 mailbox (SEQ-SIM-MB): selective receive + link/monitor + trap_exit.");
        out.w("// Messages are tag + 4 i64 slots. Diagnostic 3001.");
        out.w("");
        out.open("struct MbMsg");
        out.w("tag: i64,");
        out.w("v0: i64,");
        out.w("v1: i64,");
        out.w("v2: i64,");
        out.w("v3: i64,");
        out.close_nosemi();
        out.w("");
        out.open("struct SimMailbox");
        out.w("q: [MbMsg; 16],");
        out.w("head: i64,");
        out.w("tail: i64,");
        // G6 logical clock: ticks counts round invocations for this
        // server; wait_until is 0 (not waiting), a deadline tick, or
        // -1 (after infinity: wait forever).
        out.w("ticks: i64,");
        out.w("wait_until: i64,");
        out.close_nosemi();
        out.w("");
        out.open("struct RoundOut");
        out.w("mb: SimMailbox,");
        out.w("caller: SimMailbox,");
        out.w("exited: bool,");
        out.w("reason: i64,");
        out.close_nosemi();
        out.w("");
        // G7 item B: an mb-client returns MbRet { v, mb } — the
        // received i64 value plus the updated caller mailbox
        // (SimMailbox is passed by value, so the removal inside the
        // client must be carried back in the return value; the caller
        // writes .mb back into its own mailbox variable).
        out.open("struct MbRet");
        out.w("v: i64,");
        out.w("mb: SimMailbox,");
        out.close_nosemi();
        out.w("");
        out.open("fn sim_mailbox_new() -> SimMailbox");
        // muse 48588: repeat form for the zero queue (probe-verified
        // for scalar-field struct elements, slots independent).
        out.w(
            "return SimMailbox { q: [MbMsg { tag: 0, v0: 0, v1: 0, v2: 0, v3: 0 }; 16], head: 0, tail: 0, ticks: 0, wait_until: 0 };",
        );
        out.close_nosemi();
        out.w("");
        out.open(
            "fn sim_send(mb: SimMailbox, tag: i64, v0: i64, v1: i64, v2: i64, v3: i64) -> SimMailbox",
        );
        out.w(&format!(
            "if mb.tail >= {} {{ panic({}); }};",
            crate::actor_mb::MB_CAP,
            crate::actor_mb::SIM_PANIC
        ));
        out.w("mb.q[mb.tail] = MbMsg { tag: tag, v0: v0, v1: v1, v2: v2, v3: v3 };");
        out.w("mb.tail = mb.tail + 1;");
        out.w("return mb;");
        out.close_nosemi();
        out.w("");
        out.open("fn sim_remove(mb: SimMailbox, idx: i64) -> SimMailbox");
        out.w("let j = idx;");
        out.open("while j + 1 < mb.tail");
        out.w("mb.q[j] = mb.q[j + 1];");
        out.w("j = j + 1;");
        out.close_nosemi();
        out.w("mb.tail = mb.tail - 1;");
        out.w("return mb;");
        out.close_nosemi();
        out.w("");
        // muse 48588 (esa gen scale, item ii): one <srv>_send_step
        // helper per mailbox server, fusing enqueue + round. The
        // inline form made every send site in main pay two
        // SimMailbox-by-value copies (sim_send in/out, round in)
        // expanded per field by the sla frontend — 92% of an
        // 11862-instruction main (after_wait_timeout). The helper
        // pays that once; each site keeps only the RoundOut
        // extraction. Sorted for deterministic emission; the
        // <srv>_round forward reference is fine (helpers are
        // emitted before the round functions).
        let mut srvs: Vec<&String> =
            self.mb_servers.iter().map(|k| &k.0).collect();
        srvs.sort();
        srvs.dedup();
        for srv in srvs {
            out.open(&format!(
                "fn {}_send_step(mb_srv: SimMailbox, caller: SimMailbox, self_pid: i64, tag: i64, v0: i64, v1: i64, v2: i64, v3: i64) -> RoundOut",
                srv
            ));
            out.w("let m = sim_send(mb_srv, tag, v0, v1, v2, v3);");
            out.w(&format!("return {}_round(m, caller, self_pid);", srv));
            out.close_nosemi();
            out.w("");
        }
    }


    /// G12 (L12, muse #26741 ruling A): in a mailbox module, a send
    /// from main/0 to a known non-mailbox server that carries self()
    /// — followed by a receive in main — can never be answered: the
    /// G3 server's reply does not enter mb_main, so the receive
    /// waits forever and the program panics 3001 at runtime. Refuse
    /// 3002 at translation time instead. Fire-and-forget sends (no
    /// self() in the message, or no later receive in main) are not
    /// blocked. B (interop) was deferred by the ruling; C (keep the
    /// panic) was rejected. Called from collect_mb once mb_servers
    /// is built; this file has room under the 700-line cap.
    pub fn check_mb_g3_sends(&self) -> Result<(), Refusal> {
        if self.mb_servers.is_empty() {
            return Ok(());
        }
        let Some(main_clauses) =
            self.module.get_func(&("main".to_string(), 0)).cloned()
        else {
            return Ok(());
        };
        let body = &main_clauses[0].body;
        // Sends per statement (explicit stack walk; a send may sit
        // inside a case branch of a main statement).
        let mut sends: Vec<(usize, Node, Node)> = Vec::new();
        for (i, stmt) in body.iter().enumerate() {
            let mut stack = vec![stmt.clone()];
            while let Some(n) = stack.pop() {
                if let Node::Send { to, msg } = &n {
                    sends.push((i, (**to).clone(), (**msg).clone()));
                }
                stack.extend(node_children(&n));
            }
        }
        for (i, to, msg) in &sends {
            let Node::Var(v) = to else { continue };
            let Some((_, (srv, cargs))) =
                self.spawn_map.iter().find(|(n, _)| n == v)
            else {
                continue;
            };
            let key = (srv.clone(), cargs.len());
            if self.mb_servers.contains(&key) {
                continue;
            }
            if !contains_call(msg, "self") {
                continue;
            }
            let mut later_recv = false;
            for stmt in &body[i + 1..] {
                let mut stack = vec![stmt.clone()];
                while let Some(n) = stack.pop() {
                    if matches!(n, Node::Receive { .. }) {
                        later_recv = true;
                        break;
                    }
                    stack.extend(node_children(&n));
                }
                if later_recv {
                    break;
                }
            }
            if later_recv {
                return Err(Refusal::new(
                    "3002",
                    "send from mailbox context to non-mailbox server with a reply awaited in main (L12)".to_string(),
                ));
            }
        }
        Ok(())
    }

    /// G13 (L12, muse #26801 ruling A): the L12 guard above only
    /// scans main/0, so a helper function that sends a message
    /// carrying self() to a pid outside the mailbox escapes it. The
    /// send would then fall through to the generic "send to unknown
    /// pid" refusal, or worse reach a runtime panic 3001 when the
    /// caller awaits a reply that has no route back. Lock every such
    /// shape at collect time as a loud 3002 refusal with the interop
    /// reason. A send whose target is bound by a spawn in the same
    /// function is local to that function and is fine; a send to a
    /// parameter or receive-bound pid is not. Fire-and-forget sends
    /// (no self() in the message) are not blocked.
    pub fn check_l12_interop(&self) -> Result<(), Refusal> {
        // G13 K1 (muse #26801 ruling A): the reply has no route back
        // ONLY when the module has a mailbox server. With an
        // mb-server present, main runs in mailbox mode (mb_main) and
        // a G3 server's direct reply to main's pid bypasses the
        // mailbox, so a helper's send carrying self() to a G3 server
        // would fall to a runtime panic 3001 — refuse it here at
        // emission time. In a pure-G3 module (no mb-server) the
        // direct-round path carries the reply back inline (b_actor,
        // actor_msg, actor_two all rely on it), so there is nothing
        // to lock and the check must not fire.
        if self.mb_servers.is_empty() {
            return Ok(());
        }
        for (key, _) in self.module.funcs.clone() {
            if key.0 == "main" {
                continue;
            }
            let Some(clauses) = self.module.get_func(&key) else {
                continue;
            };
            for cl in clauses {
                let mut local_pids: HashSet<String> = HashSet::new();
                let mut stack: Vec<Node> = cl.body.clone();
                while let Some(n) = stack.pop() {
                    if let Node::Match { pat, expr } = &n {
                        if let Node::Call { module, name, .. } = &**expr {
                            if module.is_none()
                                && (name == "spawn" || name == "spawn_link")
                            {
                                if let Node::Var(pv) = &**pat {
                                    local_pids.insert(pv.clone());
                                }
                            }
                        }
                    }
                    stack.extend(node_children(&n));
                }
                let mut stack: Vec<Node> = cl.body.clone();
                while let Some(n) = stack.pop() {
                    if let Node::Send { to, msg } = &n {
                        if let Node::Var(v) = &**to {
                            if !local_pids.contains(v) && contains_call(msg, "self") {
                                return Err(Refusal::new(
                                    "3002",
                                    format!(
                                        "L12 互通未立项: {} sends a message carrying self() to pid {} outside the mailbox; the reply has no route back (muse #26801)",
                                        key.0, v
                                    ),
                                ));
                            }
                        }
                    }
                    stack.extend(node_children(&n));
                }
            }
        }
        Ok(())
    }

    /// Lower a send to an mb-server from main/0: enqueue + run one
    /// round + exit propagation for main's links/monitors.
    pub fn lower_mb_send(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        pidvar: &str,
        srv_key: &FnKey,
    ) -> Result<Val, Refusal> {
        if !self.mb_in_main {
            return Err(Refusal::new(
                "3003",
                "send to mailbox server only in main/0".to_string(),
            ));
        }
        let msg = match node {
            Node::Send { msg, .. } => (**msg).clone(),
            _ => unreachable!(),
        };
        let (tag, slots) = self.lower_message(&msg, env, w, "0")?;
        let mbvar = format!("mb_{}", pidvar);
        let pidcode = self.pid_code(pidvar).unwrap_or(0);
        let srv = &srv_key.0;
        w.w(&format!(
            "// SEQ-SIM-MB: {} ! msg -> enqueue + {}_round() (diagnostic 3001)",
            pidvar, srv
        ));
        // muse 48588 item (ii): fused send_step helper (see
        // emit_mb_helpers) instead of inline sim_send + round.
        let r = self.tmp();
        w.w(&format!(
            "let {} = {}_send_step({}, mb_main, {}, {}, {}, {}, {}, {});",
            r, srv, mbvar, pidcode, tag, slots[0], slots[1], slots[2],
            slots[3]
        ));
        w.w(&format!("{} = {}.mb;", mbvar, r));
        w.w(&format!("mb_main = {}.caller;", r));
        // G7 item A: the server may have ended in this round; the
        // main-side wait loop only drives servers still alive.
        w.w(&format!(
            "if {}.exited {{ alive_{} = false; }};",
            r, pidvar
        ));
        self.emit_mb_exit_propagation(&r, pidvar, w);
        Ok(Val::new(
            Code::Str("0".to_string()),
            Ty::I64,
            Some(Value::Int(0)),
        ))
    }

    /// Lower a reply send inside a round body (`From ! Msg` where
    /// From was bound by the receive pattern): enqueue into the
    /// caller mailbox. No round call: the caller is main/0.
    pub fn lower_mb_reply(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        let msg = match node {
            Node::Send { msg, .. } => (**msg).clone(),
            _ => unreachable!(),
        };
        let (tag, slots) = self.lower_message(&msg, env, w, "self_pid")?;
        w.w("// SEQ-SIM-MB: reply to caller (diagnostic 3001)");
        w.w(&format!(
            "caller = sim_send(caller, {}, {}, {}, {}, {});",
            tag, slots[0], slots[1], slots[2], slots[3]
        ));
        Ok(Val::new(
            Code::Str("0".to_string()),
            Ty::I64,
            Some(Value::Int(0)),
        ))
    }

    /// Lower a send to self() (G7 item A): enqueue into the sender's
    /// own mailbox without running a round. The message is received
    /// on the next round (server) or the next receive (main), like
    /// Erlang — this is what lets a server reply "late", one round
    /// after the message that triggered it. In a round the mailbox
    /// is `mb`; in main/0 it is `mb_main`. Anywhere else (non-mb
    /// module, scalar function) refuse 3002 as before.
    pub fn lower_mb_self_send(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        if !self.mb_uses {
            return Err(Refusal::new(
                "3002",
                "send to unknown pid".to_string(),
            ));
        }
        // G7 item B: in an mb-client function the sender's mailbox
        // is the caller's mb (mb_caller_var); in a round it is `mb`,
        // in main/0 it is `mb_main`.
        let (mbvar, self_pid) = if self.mb_in_round {
            ("mb".to_string(), "self_pid".to_string())
        } else if self.mb_in_main {
            ("mb_main".to_string(), "0".to_string())
        } else if let Some(v) = &self.mb_caller_var {
            (v.clone(), "0".to_string())
        } else {
            return Err(Refusal::new(
                "3002",
                "send to unknown pid".to_string(),
            ));
        };
        let msg = match node {
            Node::Send { msg, .. } => (**msg).clone(),
            _ => unreachable!(),
        };
        let (tag, slots) = self.lower_message(&msg, env, w, &self_pid)?;
        w.w("// SEQ-SIM-MB: self() ! msg -> enqueue into own mailbox, no round (diagnostic 3001)");
        w.w(&format!(
            "{} = sim_send({}, {}, {}, {}, {}, {});",
            mbvar, mbvar, tag, slots[0], slots[1], slots[2], slots[3]
        ));
        Ok(Val::new(
            Code::Str("0".to_string()),
            Ty::I64,
            Some(Value::Int(0)),
        ))
    }


}

impl Translator {
    /// Lower a link-family call in main/0 (link/unlink/monitor/
    /// demonitor/process_flag). Only reachable from main/0
    /// straight-line code (collect_mb refuses all other placements);
    /// lower_tests re-lowers the same statements, so the operation
    /// is an exact replay: link is idempotent, monitor replays the
    /// same ref id, demonitor/process_flag replay their state.
    /// G14 (C2): the pre-assigned monitor ref id of the helper
    /// currently being lowered (`cur_fn`), for its monitor call on
    /// `target` (a formal parameter). The helper body returns this
    /// id and the main call site records the same id in mb_mons.
    pub(crate) fn link_helper_monitor_id(&self, target: &str) -> Result<i64, Refusal> {
        let no = || {
            Refusal::new("3004", "monitor only in main/0".to_string())
        };
        let key = self.cur_fn.clone().ok_or_else(no)?;
        let params = self.link_params.get(&key).ok_or_else(no)?;
        let clauses = self.module.get_func(&key).ok_or_else(no)?;
        for p in params {
            if p.kind != "monitor" {
                continue;
            }
            if let Some(Node::Var(v)) = clauses[0].args.get(p.idx) {
                if v == target {
                    return p.id.ok_or_else(|| {
                        Refusal::new(
                            "3004",
                            "monitor helper has no ref id".to_string(),
                        )
                    });
                }
            }
        }
        Err(no())
    }

    pub fn lower_link_family(
        &mut self,
        name: &str,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        let zero = || {
            Val::new(
                Code::Str("0".to_string()),
                Ty::I64,
                Some(Value::Int(0)),
            )
        };
        // A link-family call outside main/0 lowering (the @test
        // replay runs with mb_in_main set, see lower_tests) is
        // refused by collect_mb already; here we only handle the
        // main/0 pass and its exact replay.
        // G14 (C2): inside a link-helper body (not main), the call
        // only produces its value — the bookkeeping is applied at
        // the main call site (see lower_call). link/unlink touch
        // no translator state here; monitor returns its
        // pre-assigned table id (the same id the call site records
        // in mb_mons).
        if !self.mb_in_main {
            match name {
                "link" | "unlink" => {
                    if !matches!(&args[0], Node::Var(_)) {
                        return Err(Refusal::new(
                            "3004",
                            format!("{}/1 target must be a pid variable", name),
                        ));
                    }
                    let _ = (env, w);
                    return Ok(zero());
                }
                "monitor" => {
                    let target = match &args[1] {
                        Node::Var(v) => v.clone(),
                        _ => {
                            return Err(Refusal::new(
                                "3004",
                                "monitor/2 target must be a pid variable"
                                    .to_string(),
                            ));
                        }
                    };
                    let id = self.link_helper_monitor_id(&target)?;
                    let _ = (env, w);
                    return Ok(Val::new(
                        Code::Str(id.to_string()),
                        Ty::I64,
                        Some(Value::Int(id)),
                    ));
                }
                _ => {
                    return Err(Refusal::new(
                        "3004",
                        format!("{} only in main/0", name),
                    ));
                }
            }
        }
        match name {
            "link" | "unlink" => {
                let target = match &args[0] {
                    Node::Var(v) => v.clone(),
                    _ => {
                        return Err(Refusal::new(
                            "3004",
                            format!("{}/1 target must be a pid variable", name),
                        ));
                    }
                };
                if name == "link" {
                    if !self.mb_links.contains(&target) {
                        self.mb_links.push(target);
                    }
                } else if let Some(pos) =
                    self.mb_links.iter().position(|t| t == &target)
                {
                    self.mb_links.remove(pos);
                }
                let _ = (env, w);
                Ok(zero())
            }
            "monitor" => {
                let target = match &args[1] {
                    Node::Var(v) => v.clone(),
                    _ => {
                        return Err(Refusal::new(
                            "3004",
                            "monitor/2 target must be a pid variable".to_string(),
                        ));
                    }
                };
                // Always a fresh ref id. The @test replay re-lowers
                // main after reset_mb_main_state, so it assigns the
                // same ids in the same order (exact replay).
                let id = self.mb_mon_next;
                self.mb_mon_next += 1;
                self.mb_mons.push((target, "process".to_string(), id));
                Ok(Val::new(
                    Code::Str(id.to_string()),
                    Ty::I64,
                    Some(Value::Int(id)),
                ))
            }
            "demonitor" => {
                let r = self.lower_expr(&args[0], env, w, None, None)?;
                let id = match r.statik {
                    Some(Value::Int(id)) => id,
                    _ => {
                        return Err(Refusal::new(
                            "3004",
                            "demonitor ref must be a monitor/2 result".to_string(),
                        ));
                    }
                };
                if let Some(pos) = self.mb_mons.iter().position(|(_, _, i)| *i == id) {
                    self.mb_mons.remove(pos);
                } else {
                    return Err(Refusal::new(
                        "3004",
                        "demonitor of a ref this module never monitored"
                            .to_string(),
                    ));
                }
                Ok(zero())
            }
            "process_flag" => {
                let old = self.mb_trap;
                if let Node::Atom(flag) = &args[0] {
                    if flag != "trap_exit" {
                        return Err(Refusal::new(
                            "3004",
                            "only process_flag(trap_exit, Bool) supported".to_string(),
                        ));
                    }
                } else {
                    return Err(Refusal::new(
                        "3004",
                        "only process_flag(trap_exit, Bool) supported".to_string(),
                    ));
                }
                match &args[1] {
                    Node::Atom(b) if b == "true" => self.mb_trap = true,
                    Node::Atom(b) if b == "false" => self.mb_trap = false,
                    _ => {
                        return Err(Refusal::new(
                            "3004",
                            "process_flag(trap_exit, Bool) needs a boolean literal"
                                .to_string(),
                        ));
                    }
                }
                Ok(Val::new(
                    Code::Str(if old { "true" } else { "false" }.to_string()),
                    Ty::Bool,
                    Some(Value::Atom(if old {
                        "true".to_string()
                    } else {
                        "false".to_string()
                    })),
                ))
            }
            _ => unreachable!(),
        }
    }
}
