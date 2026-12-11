//! main/0 and @test lowering (mirrors Python
//! _lower_main/_lower_main_stmt/_lower_tests).
use crate::expr::VEnv;
use crate::testassert::{ collect_pat_vars, collect_ref_vars };
use crate::{ Translator, Writer };
use esa_ast::value::{ Env };
use esa_ast::{ Code, FnKey, Node, Refusal, Ty, Val, Value };
use esa_ast::ty::{ float_lit };
use std::collections::{ HashMap, HashSet };

impl Translator {
    pub(crate) fn lower_main(&mut self, out: &mut Writer) -> Result<(), Refusal> {
        let main = self
            .module
            .get_func(&("main".to_string(), 0))
            .cloned()
            .ok_or_else(|| Refusal::new("4012", "no main/0".to_string()))?;
        let info = self.fn_info(&("main".to_string(), 0)).clone();
        out.open("fn main() -> i32");
        // G5: mailbox state is tracked linearly through main/0; the
        // @test pass (lower_tests) replays the same statements after
        // a reset, so both passes assign the same ref ids.
        self.reset_mb_main_state();
        self.mb_in_main = true;
        // G14 (C2): lowering main/0 (cur_fn for lower_link_family).
        self.cur_fn = Some(("main".to_string(), 0));
        // G7 item B: calls from main/0 to an mb-client pass mb_main.
        self.mb_caller_var = Some("mb_main".to_string());
        if self.mb_uses {
            out.w("let mb_main = sim_mailbox_new();");
        }
        let mut env: VEnv = HashMap::new();
        let mut eval_env: Env = HashMap::new();
        if let Some(formats) = self.literal_tuple_display_body(&main) {
            for stmt in &formats {
                self.lower_print_stmt_exact_line_end(stmt, &mut env, out, &info, Some(&eval_env))?;
            }
        } else {
            for (i, stmt) in main[0].body.iter().enumerate() {
                // G14 (C1): a statement-form receive leaks exactly the
                // clause bindings its later statements use (see
                // recv_leak_for); the set is cleared after the statement
                // so no later receive inherits it.
                if let Node::Receive { clauses, .. } = stmt {
                    let later = &main[0].body[i + 1..];
                    let leak = self.recv_leak_for(clauses, &env, later);
                    self.recv_leak_names = leak;
                }
                self.lower_main_stmt(stmt, &mut env, out, &info, &mut eval_env)?;
                self.recv_leak_names.clear();
            }
        }
        self.mb_in_main = false;
        self.mb_caller_var = None;
        self.cur_fn = None;
        out.w("return 0;");
        out.close_nosemi();
        out.w("");
        Ok(())
    }

    pub(crate) fn lower_main_stmt(
        &mut self,
        stmt: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
        eval_env: &mut Env,
    ) -> Result<(), Refusal> {
        if let Node::Match { pat, expr } = stmt {
            if let Node::Call { module, name, .. } = &**expr {
                // G13 (C9): spawn_link binds a pid exactly like
                // spawn (and a spawn_link of a server fun gets its
                // mailbox here too — walk_spawn records it in the
                // spawn_map).
                if module.is_none() && (name == "spawn" || name == "spawn_link") {
                    // G5: a spawned mailbox server gets its mailbox
                    // here (the spawn itself is lowered at the send
                    // site, like G3).
                    if let Node::Var(pv) = &**pat {
                        // G14 (C2): bind the spawned pid into env
                        // as its i64 code. The old actor paths
                        // (link/send/receive patterns) look pids up
                        // statically via pid_codes and never noticed
                        // the binding was missing; a link-helper call
                        // passes the pid as a real argument, so the
                        // arg lowering needs it in env (else 4011).
                        // A pid is an i64 code in the sim, so the
                        // binding is exact, not an approximation.
                        if let Some(code) = self.pid_code(pv) {
                            env.insert(
                                pv.clone(),
                                Val::new(
                                    Code::Str(code.to_string()),
                                    Ty::I64,
                                    Some(Value::Int(code)),
                                ),
                            );
                            eval_env.insert(pv.clone(), Value::Int(code));
                        }
                        if let Some((_, (srv, cargs))) =
                            self.spawn_map.iter().find(|(n, _)| n == pv)
                        {
                            let key = (srv.clone(), cargs.len());
                            if self.is_mb_server(&key) {
                                w.w(&format!(
                                    "let mb_{} = sim_mailbox_new();",
                                    pv
                                ));
                                // G7 item A: alive flag for the
                                // main-side wait loop (cleared when a
                                // round reports the server exited).
                                w.w(&format!("let alive_{} = true;", pv));
                            }
                        }
                    }
                    return Ok(());
                }
            }
            if let Node::Receive { clauses, after } = &**expr {
                // G6: receive-as-value in main/0 of a mailbox module.
                // (Anywhere else lower_expr refuses it 3002 below.)
                if self.mb_uses && self.mb_in_main {
                    let v = self.lower_mb_receive_value(
                        clauses,
                        after,
                        env,
                        w,
                        info,
                        &HashMap::new(),
                        "mb_main",
                        true,
                    )?;
                    let atoms = info.atom_codes.clone();
                    self.match_value(pat, v, env, w, Some(&atoms))?;
                    if let Ok(sv) = self.ev.ev(expr, &mut eval_env.clone()) {
                        if let Ok(Some(b)) =
                            esa_eval::ev_match(pat, &sv, &mut eval_env.clone())
                        {
                            for (k, val) in b {
                                eval_env.insert(k, val);
                            }
                        }
                    }
                    return Ok(());
                }
            }
            if let Node::Case { .. } = &**expr {
                // G14 (C6): case in value position as a match RHS.
                let v = self.lower_case_value(expr, env, w, info, &HashMap::new())?;
                let atoms = info.atom_codes.clone();
                self.match_value(pat, v, env, w, Some(&atoms))?;
                if let Ok(sv) = self.ev.ev(expr, &mut eval_env.clone()) {
                    if let Ok(Some(b)) =
                        esa_eval::ev_match(pat, &sv, &mut eval_env.clone())
                    {
                        for (k, val) in b {
                            eval_env.insert(k, val);
                        }
                    }
                }
                return Ok(());
            }
            let atoms = info.atom_codes.clone();
            let v = self.lower_match_rhs(pat, expr, env, w, Some(&atoms))?;
            self.match_value(pat, v, env, w, Some(&atoms))?;
            if let Ok(sv) = self.ev.ev(expr, &mut eval_env.clone()) {
                if let Ok(Some(b)) =
                    esa_eval::ev_match(pat, &sv, &mut eval_env.clone())
                {
                    for (k, val) in b {
                        eval_env.insert(k, val);
                    }
                }
            }
            return Ok(());
        }
        if let Node::Call { module, name, .. } = stmt {
            if module.as_deref() == Some("io") && name == "format" {
                self.lower_print_stmt(stmt, env, w, info, Some(eval_env))?;
                return Ok(());
            }
        }
        if let Node::Case { .. } = stmt {
            self.lower_case_stmt(stmt, env, w, info, &HashMap::new())?;
            return Ok(());
        }
        if let Node::Try { .. } = stmt {
            let atoms = info.atom_codes.clone();
            self.lower_try(stmt, env, w, Some(&atoms))?;
            return Ok(());
        }
        if matches!(stmt, Node::Send { .. } | Node::Receive { .. }) {
            self.lower_stmt(stmt, env, w, info, &HashMap::new())?;
            return Ok(());
        }
        let atoms = info.atom_codes.clone();
        let v = self.lower_expr(stmt, env, w, Some(&atoms), None)?;
        if matches!(stmt, Node::Call { .. }) {
            w.w(&format!("{};", v.code.as_str()));
        }
        Ok(())
    }

    pub(crate) fn lower_tests(&mut self, out: &mut Writer) -> Result<(), Refusal> {
        let main = match self.module.get_func(&("main".to_string(), 0)) {
            Some(m) => m.clone(),
            None => return Ok(()),
        };
        let info = self.fn_info(&("main".to_string(), 0)).clone();
        // G3 (#24598): a main with no assertions must not emit an empty
        // @test block ("无值不发"). Buffer the body first and emit the
        // @test wrapper only if at least one assertion was written
        // (counter moved past its 100 start). With assertions the output
        // is byte-identical to before.
        let mut body = Writer::new();
        body.ind = 1;
        let mut env: VEnv = HashMap::new();
        let mut eval_env: Env = HashMap::new();
        let mut counter: i64 = 100;
        let mut positive_replay = true;
        // G6: variables bound by skipped statements (spawn matches,
        // receive-value matches, and anything that depends on them)
        // are unavailable in the @test replay: the replay never
        // declares mb_main / mb_<pid>, so a statement that references
        // them cannot be lowered (it would fail 4011 unbound). Such
        // statements are skipped, transitively; dropping an assertion
        // is safe, inventing a value is not.
        let mut unavailable: HashSet<String> = HashSet::new();
        self.reset_mb_main_state();
        self.recv_leak_names.clear();
        self.mb_in_main = true;
        // G14 (C2): replaying main/0 (cur_fn for lower_link_family).
        self.cur_fn = Some(("main".to_string(), 0));
        // G7 item B: the @test body declares no mailbox, so calls to
        // mb-client functions are skipped (see below); mb_caller_var
        // stays None here.
        self.mb_caller_var = None;
        let formats = self.literal_tuple_display_body(&main);
        let source = formats.as_deref().unwrap_or(&main[0].body);
        for stmt in source {
            if let Node::Match { pat, expr } = stmt {
                if let Node::Call { module, name, .. } = &**expr {
                    // G13 (C9): a spawn_link match is skipped in the
                    // @test replay exactly like a spawn match.
                    if module.is_none() && (name == "spawn" || name == "spawn_link") {
                        collect_pat_vars(pat, &mut unavailable);
                        continue;
                    }
                }
                if matches!(&**expr, Node::Receive { .. }) {
                    // G6: receive-as-value needs mb_main, which the
                    // @test body does not declare; skip the match.
                    collect_pat_vars(pat, &mut unavailable);
                    continue;
                }
                // G7 item B: a call to an mb-client needs a mailbox
                // argument, which the @test body does not declare;
                // skip the match (its bound vars become unavailable).
                if let Node::Call { module, name, args } = &**expr {
                    if module.is_none() {
                        let key: FnKey = (name.clone(), args.len());
                        if self.mb_clients.contains(&key) {
                            collect_pat_vars(pat, &mut unavailable);
                            continue;
                        }
                    }
                }
                // G14 (C2): a call to a link-helper needs a spawn
                // pid, which the @test body does not declare (the
                // spawn match is skipped); skip the match — its
                // bound vars become unavailable, and the bookkeeping
                // belongs to main/0, not the replay.
                if let Node::Call { module, name, args } = &**expr {
                    if module.is_none() {
                        let key: FnKey = (name.clone(), args.len());
                        if self.link_params.contains_key(&key) {
                            collect_pat_vars(pat, &mut unavailable);
                            continue;
                        }
                    }
                }
                {
                    let mut refs: HashSet<String> = HashSet::new();
                    collect_ref_vars(expr, &HashSet::new(), &mut refs);
                    // Spawn pid variables need no env lookup at call
                    // sites (actor calls drop pid arguments), so they
                    // never make a statement unreplayable. G13 (C9):
                    // spawn_link pids count too.
                    for (pv, _) in &self.spawn_map {
                        refs.remove(pv);
                    }
                    for pv in &self.spawn_pids {
                        refs.remove(pv);
                    }
                    if refs.iter().any(|v| unavailable.contains(v)) {
                        collect_pat_vars(pat, &mut unavailable);
                        continue;
                    }
                }
                let checked_match = matches!(&**pat, Node::Int(_))
                    || matches!(&**pat, Node::Var(name) if env.contains_key(name));
                let atoms = info.atom_codes.clone();
                let v = if matches!(&**expr, Node::Case { .. }) {
                    self.lower_case_value(expr, &mut env, &mut body, &info, &HashMap::new())?
                } else {
                    self.lower_match_rhs(pat, expr, &mut env, &mut body, Some(&atoms))?
                };
                self.match_value(pat, v, &mut env, &mut body, Some(&atoms))?;
                if let Ok(sv) = self.ev.ev(expr, &mut eval_env.clone()) {
                    match esa_eval::ev_match(pat, &sv, &eval_env) {
                        Ok(Some(b)) => eval_env.extend(b),
                        Ok(None) if checked_match => {
                            // This checked match fails in the source.
                            // Do not synthesize a passing @test from
                            // assertions after that failure. The real
                            // main retains the checked match.
                            positive_replay = false;
                            break;
                        }
                        _ => {}
                    }
                }
                continue;
            }
            if let Node::Call { module, name, args } = stmt {
                if module.as_deref() == Some("io") && name == "format" {
                    self.test_print_args(stmt, &mut env, &mut body, &info, &eval_env, &mut counter)?;
                    continue;
                }
                // G7 item B: a call to an mb-client needs a mailbox
                // argument, which the @test body does not declare;
                // skip the statement.
                if module.is_none() {
                    let key: FnKey = (name.clone(), args.len());
                    if self.mb_clients.contains(&key) {
                        continue;
                    }
                }
                // G14 (C2): a call to a link-helper needs a spawn
                // pid, which the @test body does not declare (the
                // spawn match is skipped); skip the statement — its
                // bookkeeping belongs to main/0, not the replay.
                if module.is_none() {
                    let key: FnKey = (name.clone(), args.len());
                    if self.link_params.contains_key(&key) {
                        continue;
                    }
                }
                if module.is_none() {
                    let key: FnKey = (name.clone(), args.len());
                    if let Some(finfo) = self.fns.iter().find(|(k, _)| k == &key).map(|(_, f)| f.clone()) {
                        if finfo.kind == "actor_client" {
                            let atoms = info.atom_codes.clone();
                            let v = self.lower_expr(stmt, &mut env, &mut body, Some(&atoms), None)?;
                            counter += 1;
                            body.w(&format!(
                                "if {} != 0 {{ panic({}); }};",
                                v.code.as_str(),
                                counter
                            ));
                            continue;
                        }
                    }
                    let sv = self.ev.ev(stmt, &mut eval_env.clone()).ok();
                    match &sv {
                        Some(Value::Int(n)) => {
                            let atoms = info.atom_codes.clone();
                            let v = self.lower_expr(stmt, &mut env, &mut body, Some(&atoms), None)?;
                            counter += 1;
                            // G46 (B4): a Tri return triple asserts
                            // its int slot (struct-vs-int type error).
                            // G47 (C): a Dual return triple asserts its
                            // int slot the same way (m_dp_mix).
                            let code = if self.is_tri_out(&v) || self.is_dual_out(&v) {
                                format!("{}.i", v.code.as_str())
                            } else {
                                v.code.as_str().to_string()
                            };
                            body.w(&format!(
                                "if {} != {} {{ panic({}); }};",
                                code,
                                n,
                                counter
                            ));
                            continue;
                        }
                        Some(Value::Float(f)) => {
                            let atoms = info.atom_codes.clone();
                            let v = self.lower_expr(stmt, &mut env, &mut body, Some(&atoms), None)?;
                            counter += 1;
                            // G46 (B4): a Tri return triple asserts
                            // its float slot, same type error as Int.
                            // G47 (C): a Dual return triple asserts its
                            // float slot the same way (m_dp_mix).
                            let code = if self.is_tri_out(&v) || self.is_dual_out(&v) {
                                format!("{}.f", v.code.as_str())
                            } else {
                                v.code.as_str().to_string()
                            };
                            body.w(&format!(
                                "if {} != {} {{ panic({}); }};",
                                code,
                                float_lit(*f),
                                counter
                            ));
                            continue;
                        }
                        Some(Value::Atom(a)) => {
                            let atoms = info.atom_codes.clone();
                            let v = self.lower_expr(stmt, &mut env, &mut body, Some(&atoms), None)?;
                            let exp: Option<String> = {
                                let finfo = self.fns.iter().find(|(k, _)| k == &key).map(|(_, f)| f.clone());
                                if let Some(finfo) = finfo {
                                    if finfo.kind == "actor_client" {
                                        Some("0".to_string())
                                    } else if finfo.ret_type == Some(Ty::Bool)
                                        && (a == "true" || a == "false")
                                    {
                                        // G11 Item 2: a bool-returning
                                        // function asserts literally.
                                        Some(a.clone())
                                    } else if let Some((_, c)) = finfo.atom_codes.iter().find(|(n, _)| n == a) {
                                        Some(c.to_string())
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            };
                            if let Some(exp) = exp {
                                counter += 1;
                                body.w(&format!(
                                    "if {} != {} {{ panic({}); }};",
                                    v.code.as_str(),
                                    exp,
                                    counter
                                ));
                            }
                            continue;
                        }
                        _ => {}
                    }
                    let atoms = info.atom_codes.clone();
                    let v = self.lower_expr(stmt, &mut env, &mut body, Some(&atoms), None)?;
                    body.w(&format!("{};", v.code.as_str()));
                    continue;
                }
            }
            if matches!(stmt, Node::Send { .. } | Node::Receive { .. }) {
                // G14 (C1): a skipped receive binds nothing in the
                // replay, so its clause-bound variables (that are
                // not already bound) become unavailable — a later
                // statement using one is skipped, never a 4011.
                if let Node::Receive { clauses, .. } = stmt {
                    for cl in clauses {
                        let mut vs: HashSet<String> = HashSet::new();
                        collect_pat_vars(&cl.pat, &mut vs);
                        for v in vs {
                            if !env.contains_key(&v) {
                                unavailable.insert(v);
                            }
                        }
                    }
                }
                continue;
            }
            if let Node::Try { .. } = stmt {
                let atoms = info.atom_codes.clone();
                self.lower_try(stmt, &mut env, &mut body, Some(&atoms))?;
                continue;
            }
            if let Node::Case { .. } = stmt {
                self.lower_case_stmt(stmt, &mut env, &mut body, &info, &HashMap::new())?;
                continue;
            }
        }
        self.mb_in_main = false;
        self.cur_fn = None;
        // Emit the @test wrapper only when the body holds assertions.
        if positive_replay && counter > 100 {
            out.open(&format!("@test \"{} main values\"()", self.src_name));
            out.lines.extend(body.lines);
            out.close_nosemi();
            out.w("");
        }
        Ok(())
    }
}
