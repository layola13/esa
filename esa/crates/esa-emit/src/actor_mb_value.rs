//! G6 receive-as-value in main/0: `V = receive ... end` scans
//! mb_main and yields the matching clause body value (see
//! actor_mb_emit.rs for the statement form).
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::{ Code, Node, Refusal, Ty, Val };
use std::collections::HashMap;

impl Translator {
    /// Lower a receive as a value (`V = receive ... end`): scan
    /// mailbox `mbvar`, run the matching clause body, yield its last
    /// expression as the value (i64). Clause bindings are scoped to
    /// their clause; the after body yields a value the same way.
    /// `wait` selects the G7 item A main-side wait (drive rounds
    /// while waiting, after N / after infinity); in a client
    /// function (G7 item B) wait is false, so after N is after 0
    /// there and after infinity with no match panics — a client
    /// cannot drive rounds, and no new message can arrive while
    /// main is inside the client call. A no-match receive without
    /// `after` panics like the statement form (diagnostic 3001).
    /// Only reachable from main/0 of a mailbox module (see
    /// lower_main_stmt) and, from G7 item B, from mb-client
    /// functions; anywhere else lower_expr refuses 3002.
    pub fn lower_mb_receive_value(
        &mut self,
        clauses: &[esa_ast::CaseClause],
        after: &Option<Box<esa_ast::ReceiveAfter>>,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
        dual: &HashMap<String, String>,
        mbvar: &str,
        wait: bool,
    ) -> Result<Val, Refusal> {
        let (after_kind, after_body) = self.validate_after(after)?;
        let iq = self.tmp();
        let mq = self.tmp();
        let fq = self.tmp();
        let tv = self.tmp();
        let mut plans: Vec<(String, Vec<(String, String)>)> = Vec::new();
        for cl in clauses {
            let (cond, binds) =
                self.recv_clause_match(&cl.pat, cl.guard.as_deref(), &mq, env)?;
            plans.push((cond, binds));
        }
        // G7 item A: in main/0, after N / after infinity truly
        // waits (see lower_mb_receive_main); in a client, or with
        // no after / after 0, scan once as before.
        let wait_limit = if wait {
            match after_kind {
                crate::actor_mb::AfterKind::Ms(n) => Some(n),
                crate::actor_mb::AfterKind::Infinity => {
                    Some(crate::actor_mb::MB_MAIN_INF_WAIT_TICKS)
                }
                _ => None,
            }
        } else {
            None
        };
        w.w(&format!(
            "// SEQ-SIM-MB: receive value on {} (diagnostic 3001)",
            mbvar
        ));
        w.w(&format!("let {} = 0;", tv));
        w.w(&format!("let {} = {}.head;", iq, mbvar));
        w.w(&format!("let {} = false;", fq));
        match wait_limit {
            Some(limit) => {
                let wk = self.tmp();
                w.w(&format!("let {} = 0;", wk));
                w.open(&format!("while {} < {}", wk, limit));
                // Drive one round for each alive mb-server (spawn
                // order); a server that ended is skipped, and its
                // exit is propagated by the round call itself.
                for (pidvar, srv, pidcode) in self.mb_server_list() {
                    let r = self.tmp();
                    w.open(&format!("if alive_{}", pidvar));
                    w.w(&format!(
                        "let {} = {}_round(mb_{}, mb_main, {});",
                        r, srv, pidvar, pidcode
                    ));
                    w.w(&format!("mb_{} = {}.mb;", pidvar, r));
                    w.w(&format!("mb_main = {}.caller;", r));
                    w.w(&format!(
                        "if {}.exited {{ alive_{} = false; }};",
                        r, pidvar
                    ));
                    self.emit_mb_exit_propagation(&r, &pidvar, w);
                    w.close();
                }
                self.emit_mb_receive_scan(
                    clauses, &plans, env, w, info, dual, mbvar, &iq, &mq,
                    &fq, Some(&tv), true,
                )?;
                w.open(&format!("if {}", fq));
                w.w("break;");
                w.close();
                w.w(&format!("{} = {} + 1;", wk, wk));
                w.close_nosemi();
            }
            None => {
                self.emit_mb_receive_scan(
                    clauses, &plans, env, w, info, dual, mbvar, &iq, &mq,
                    &fq, Some(&tv), false,
                )?;
            }
        }
        w.open(&format!("if !{}", fq));
        match after_kind {
            crate::actor_mb::AfterKind::None => {
                w.w("// SEQ-SIM-MB: receive value with no matching message would block (diagnostic 3001)");
                w.w(&format!("panic({});", crate::actor_mb::SIM_PANIC));
            }
            crate::actor_mb::AfterKind::Infinity => {
                // G7 item A: after infinity waited K ticks with no
                // match — a real process would block forever, so the
                // sim reports a loud deadlock diagnosis, then panics.
                w.w("// SEQ-SIM-MB: after infinity waited K ticks, no match (deadlock diagnosis, diagnostic 3001)");
                w.w(&format!(
                    "println(\"deadlock: waited {} ticks, no match\");",
                    crate::actor_mb::MB_MAIN_INF_WAIT_TICKS
                ));
                w.w(&format!("panic({});", crate::actor_mb::SIM_PANIC));
            }
            crate::actor_mb::AfterKind::Zero | crate::actor_mb::AfterKind::Ms(_) => {
                let mut aenv = env.clone();
                let vcode = self.lower_body_value(&after_body, &mut aenv, w, info, dual)?;
                w.w(&format!("{} = {};", tv, vcode));
            }
        }
        w.close();
        Ok(Val::new(Code::Str(tv), Ty::I64, None))
    }

    /// Lower a clause/after body whose last statement yields a value
    /// (receive-value form). All but the last statement lower as
    /// statements; the last yields an i64 code. `exit/1` in the body
    /// is refused 4009, like the statement form.
    pub(crate) fn lower_body_value(
        &mut self,
        body: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
        dual: &HashMap<String, String>,
    ) -> Result<String, Refusal> {
        if body.is_empty() {
            return Err(Refusal::new(
                "4012",
                "receive value clause body must not be empty".to_string(),
            ));
        }
        for stmt in body {
            if let Node::Call { module, name, .. } = stmt {
                if module.is_none() && name == "exit" {
                    return Err(Refusal::new(
                        "4009",
                        "exit/1 only in actor server body".to_string(),
                    ));
                }
            }
        }
        for stmt in &body[..body.len() - 1] {
            self.lower_stmt(stmt, env, w, info, dual)?;
        }
        self.lower_value_stmt(&body[body.len() - 1], env, w, info, dual)
    }

    /// Lower one statement as an i64 value expression.
    fn lower_value_stmt(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
        _dual: &HashMap<String, String>,
    ) -> Result<String, Refusal> {
        if let Node::Match { pat, expr } = node {
            let atoms = info.atom_codes.clone();
            let v = self.lower_expr(expr, env, w, Some(&atoms), None)?;
            let v = self.match_value(pat, v, env, w, Some(&atoms))?;
            let v = self.coerce(&v, &Ty::I64)?;
            return Ok(v.code.as_str().to_string());
        }
        if let Node::Call { module, name, .. } = node {
            if module.as_deref() == Some("io") && name == "format" {
                self.lower_print_stmt(node, env, w, info, None)?;
                return Ok("0".to_string());
            }
        }
        let atoms = info.atom_codes.clone();
        let v = self.lower_expr(node, env, w, Some(&atoms), None)?;
        let v = self.coerce(&v, &Ty::I64)?;
        Ok(v.code.as_str().to_string())
    }
}
