//! Special expression forms (mirrors Python _lower_bin/
//! _lower_comp/_lower_send/_lower_try).
//! (Lists higher-order forms live in lists.rs since G7.)
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::value::{ type_of_value, Env };
use esa_ast::{ BinSize, CaseClause, Code, Node, Refusal, Ty, Val, Value };
use std::collections::HashMap;

impl Translator {
    pub(crate) fn lower_bin(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        if let Ok(raw) = self.ev.ev(node, &mut Env::new()) {
            if let Value::Bytes(bs) = raw {
                let arr = if bs.is_empty() {
                    "[0; 0]".to_string()
                } else {
                    format!(
                        "[{}]",
                        bs.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(", ")
                    )
                };
                // The Pair describes a reusable array layout, not an Erlang
                // list. Preserve the source term tag through ordinary binding.
                return Ok(Val::new(
                    Code::Pair(arr, bs.len().to_string()),
                    Ty::List(Box::new(Ty::I64), bs.len()),
                    Some(Value::Bytes(bs)),
                ));
            }
        }
        let b = self.tmp();
        w.w(&format!("let {} = bytes_new();", b));
        let mut cur = b;
        let segs = match node {
            Node::Bin { segs } => segs,
            _ => unreachable!(),
        };
        for seg in segs {
            if let Node::BinStr(s) = seg {
                let src = self.tmp();
                w.w(&format!("let {} = format(\"{}\");", src, s));
                let nb = self.tmp();
                w.w(&format!("let {} = bytes_from_str(&{});", nb, src));
                let nc = self.tmp();
                w.w(&format!(
                    "let {} = bytes_concat(&{}, &{});",
                    nc, cur, nb
                ));
                cur = nc;
                continue;
            }
            let (e, size, typ) = match seg {
                Node::BinSeg { e, size, typ } => (e, size, typ),
                _ => unreachable!(),
            };
            let v = self.lower_expr(e, env, w, None, None)?;
            if typ == "binary" {
                if v.ty == Ty::Bytes {
                    let nc = self.tmp();
                    w.w(&format!(
                        "let {} = bytes_concat(&{}, &{});",
                        nc,
                        cur,
                        v.code.as_str()
                    ));
                    cur = nc;
                } else if let Ty::List(_, n) = v.ty {
                    let arr = match &v.code {
                        Code::Pair(a, _) => a.clone(),
                        _ => v.code.as_str().to_string(),
                    };
                    for i in 0..n {
                        let nb = self.tmp();
                        w.w(&format!(
                            "let {} = bytes_push(&{}, ({}[{}] as u8));",
                            nb, cur, arr, i
                        ));
                        cur = nb;
                    }
                } else {
                    return Err(Refusal::new(
                        "4012",
                        "binary segment not bytes/list".to_string(),
                    ));
                }
                continue;
            }
            let size_n: usize = match size {
                BinSize::None => 8,
                BinSize::Var(_) => {
                    return Err(Refusal::new(
                        "4004",
                        "variable-size integer segment in construction".to_string(),
                    ));
                }
                BinSize::Lit(n) => *n as usize,
            };
            if size_n == 8 {
                let nb = self.tmp();
                w.w(&format!(
                    "let {} = bytes_push(&{}, ({} as u8));",
                    nb,
                    cur,
                    v.code.as_str()
                ));
                cur = nb;
            } else if size_n == 16 {
                for part in [
                    format!("({} / 256)", v.code.as_str()),
                    format!("({} % 256)", v.code.as_str()),
                ] {
                    let nb = self.tmp();
                    w.w(&format!(
                        "let {} = bytes_push(&{}, ({} as u8));",
                        nb, cur, part
                    ));
                    cur = nb;
                }
            } else {
                return Err(Refusal::new(
                    "4004",
                    format!("integer segment size {}", size_n),
                ));
            }
        }
        Ok(Val::new(Code::Str(cur), Ty::Bytes, None))
    }

    pub(crate) fn lower_comp(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (expr, gens) = match node {
            Node::Comp { expr, gens } => (expr, gens),
            _ => unreachable!(),
        };
        if gens[0].0.is_none() || gens[1..].iter().any(|g| g.0.is_some()) {
            return Err(Refusal::new(
                "4005",
                "only single-generator comprehensions".to_string(),
            ));
        }
        let (pat, src) = &gens[0];
        let pat = pat.clone().unwrap();
        let filters: Vec<Node> = gens[1..].iter().map(|g| g.1.clone()).collect();
        let srcv = self.lower_expr(src, env, w, atoms, None)?;
        if !matches!(srcv.ty, Ty::List(_, _)) {
            return Err(Refusal::new(
                "4005",
                "comprehension over non-list".to_string(),
            ));
        }
        let (arr, ln) = match &srcv.code {
            Code::Pair(a, l) => (a.clone(), l.clone()),
            _ => {
                // A list parameter arrives as a bare name, not an
                // (array, length) pair: refuse loudly instead of
                // panicking (G4: list-typed scalar function params
                // have no array representation).
                return Err(Refusal::new(
                    "4012",
                    "list value is not an array pair".to_string(),
                ));
            }
        };
        let (et, n) = match &srcv.ty {
            Ty::List(e, n) => ((**e).clone(), *n),
            _ => unreachable!(),
        };
        let out = self.tmp();
        let cnt = self.tmp();
        let idx = self.tmp();
        let zero = if et == Ty::I64 { "0" } else { "0.0" };
        w.w(&format!(
            "let {} = {};",
            out,
            crate::nest_pair::repeat_array(zero, n)
        ));
        w.w(&format!("let {} = 0;", cnt));
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, ln));
        let mut env2 = env.clone();
        if let Node::Var(v) = &pat {
            if v != "_" {
                env2.insert(
                    v.clone(),
                    Val::new(
                        Code::Str(format!("{}[{}]", arr, idx)),
                        et.clone(),
                        None,
                    ),
                );
            }
        } else {
            return Err(Refusal::new(
                "4005",
                "comprehension pattern must be a var".to_string(),
            ));
        }
        let mut conds: Vec<String> = Vec::new();
        for f in &filters {
            let fv = self.lower_expr(f, &mut env2, w, atoms, None)?;
            conds.push(fv.code.as_str().to_string());
        }
        if !conds.is_empty() {
            w.open(&format!("if {}", conds.join(" && ")));
        }
        let mv = self.lower_expr(expr, &mut env2, w, atoms, None)?;
        w.w(&format!("{}[{}] = {};", out, cnt, mv.code.as_str()));
        w.w(&format!("{} = {} + 1;", cnt, cnt));
        if !conds.is_empty() {
            w.close();
        }
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        let static_v = self.ev.ev(node, &mut Env::new()).ok();
        Ok(Val::new(
            Code::Pair(out, cnt),
            Ty::List(Box::new(mv.ty), n),
            static_v,
        ))
    }

    pub(crate) fn lower_send(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let _ = atoms;
        let to = match node {
            Node::Send { to, .. } => to,
            _ => unreachable!(),
        };
        // G7 item A: self() ! Msg enqueues into the sender's own
        // mailbox without running a round (see lower_mb_self_send).
        if let Node::Call { module, name, args } = &**to {
            if module.is_none() && name == "self" && args.is_empty() {
                return self.lower_mb_self_send(node, env, w);
            }
        }
        if let Node::Var(v) = &**to {
            // G5: reply send inside a round body (From ! Msg where
            // From was bound by the receive pattern) -> caller box.
            if self.mb_in_round && self.mb_reply_vars.contains(v) {
                return self.lower_mb_reply(node, env, w);
            }
            if let Some((_, (srv, cargs))) =
                self.spawn_map.iter().find(|(n, _)| n == v)
            {
                let srv = srv.clone();
                let key = (srv.clone(), cargs.len());
                // G5: send to a mailbox server -> enqueue + round.
                if self.is_mb_server(&key) {
                    return self.lower_mb_send(node, env, w, v, &key);
                }
                w.w(&format!(
                    "// SEQ-SIM: {} ! msg -> direct {}_round() call (diagnostic 3001)",
                    v, srv
                ));
                w.w(&format!("{}_round();", srv));
                return Ok(Val::new(
                    Code::Str("0".to_string()),
                    Ty::I64,
                    Some(Value::Int(0)),
                ));
            }
        }
        Err(Refusal::new("3002", "send to unknown pid".to_string()))
    }

    pub fn lower_try(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (body, of_clauses, catch_body) = match node {
            Node::Try {
                body,
                of_clauses,
                catch_body,
            } => (body, of_clauses, catch_body),
            _ => unreachable!(),
        };
        let (a, b) = if body.len() == 1 {
            if let Node::BinOp { op, l, r } = &body[0] {
                if op == "div" {
                    (l.clone(), r.clone())
                } else {
                    return Err(Refusal::new(
                        "4006",
                        "only try A div B catch error:badarith".to_string(),
                    ));
                }
            } else {
                return Err(Refusal::new(
                    "4006",
                    "only try A div B catch error:badarith".to_string(),
                ));
            }
        } else {
            return Err(Refusal::new(
                "4006",
                "only try A div B catch error:badarith".to_string(),
            ));
        };
        // divisor first (mirrors Python)
        let bv = self.lower_expr(&b, env, w, atoms, None)?;
        let av = self.lower_expr(&a, env, w, atoms, None)?;
        let sv = self.ev.ev(node, &mut Env::new()).ok();
        let tmp = self.tmp();
        if of_clauses.is_empty() {
            // Byte-identical to the frozen Python translator (try2
            // is Baseline::Python): the catch value is only
            // observable through the static print path.
            w.w(&format!("let {} = 0;", tmp));
            w.open(&format!("if {} != 0", bv.code.as_str()));
            w.w(&format!(
                "{} = {} / {};",
                tmp,
                av.code.as_str(),
                bv.code.as_str()
            ));
            w.close();
            if let Some(sv) = &sv {
                if let Ok(txt) = esa_ast::value::render_erlang(sv) {
                    w.w(&format!("// NOTE: catch value is {} (static path)", txt));
                }
            }
            let typ = match &sv {
                Some(sv) => type_of_value(sv).unwrap_or(Ty::I64),
                None => Ty::I64,
            };
            return Ok(Val::new(Code::Str(tmp), typ, sv));
        }
        // G13 (C8): with of-clauses the catch body and the of-match
        // are lowered at runtime — the @test checks the runtime
        // value, so the DivZero path must produce the catch value
        // and each body path must produce its of-body value. The
        // of-clauses only match the body value (a DivZero skips
        // them); no matching clause panics.
        w.w(&format!("let {} = 0;", tmp));
        w.open(&format!("if {} != 0", bv.code.as_str()));
        w.w(&format!(
            "{} = {} / {};",
            tmp,
            av.code.as_str(),
            bv.code.as_str()
        ));
        let scr = Val::new(Code::Str(tmp.clone()), Ty::I64, None);
        let mut first = true;
        for cl in of_clauses {
            let (cond, mut env2) = self.try_of_match(cl, &scr, env, atoms)?;
            let cond = cond.unwrap_or_else(|| "true".to_string());
            if first {
                w.open(&format!("if {}", cond));
                first = false;
            } else {
                w.else_if(&cond);
            }
            let body_node = Node::Begin {
                body: cl.body.clone(),
            };
            let bv2 = self.lower_expr(&body_node, &mut env2, w, atoms, None)?;
            if !matches!(bv2.ty, Ty::I64 | Ty::Atom) {
                return Err(Refusal::new(
                    "4012",
                    "try..of body type not supported".to_string(),
                ));
            }
            // A body that is just the pattern variable (e.g. `N ->
            // N`) lowers to the scrutinee itself: emitting `tmp =
            // tmp` would drop the old value before reading it
            // (UseAfterMove in the backend), so skip the
            // self-assignment — the value is already in tmp.
            if bv2.code.as_str() != tmp {
                w.w(&format!("{} = {};", tmp, bv2.code.as_str()));
            }
        }
        w.else_();
        let p = self.panic();
        w.w(&format!("panic({});", p));
        w.close();
        w.else_();
        let catch_node = Node::Begin {
            body: catch_body.clone(),
        };
        let cv = self.lower_expr(&catch_node, env, w, atoms, None)?;
        if !matches!(cv.ty, Ty::I64 | Ty::Atom) {
            return Err(Refusal::new(
                "4012",
                "try catch body type not supported".to_string(),
            ));
        }
        w.w(&format!("{} = {};", tmp, cv.code.as_str()));
        w.close();
        if let Some(sv) = &sv {
            if let Ok(txt) = esa_ast::value::render_erlang(sv) {
                w.w(&format!("// NOTE: try value is {} (static path)", txt));
            }
        }
        let typ = match &sv {
            Some(sv) => type_of_value(sv).unwrap_or(Ty::I64),
            None => Ty::I64,
        };
        Ok(Val::new(Code::Str(tmp), typ, sv))
    }

    /// Match one try..of clause against the i64 scrutinee (the div
    /// result): an int/atom literal becomes an equality condition, a
    /// var binds the scrutinee, `_` matches unconditionally. Guards
    /// are lowered with an empty dual map (pattern-bound vars are
    /// never dual params). Tuple/list/binary patterns are refused
    /// 4006 — the try body here is always a div, so its value is a
    /// scalar.
    fn try_of_match(
        &mut self,
        cl: &CaseClause,
        scr: &Val,
        env: &VEnv,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<(Option<String>, VEnv), Refusal> {
        let mut env2 = env.clone();
        let mut cond: Option<String> = match &cl.pat {
            Node::Int(n) => Some(format!("{} == {}", scr.code.as_str(), n)),
            Node::Atom(a) => {
                let code = match atoms {
                    Some(table) => match table.iter().find(|(n, _)| n == a) {
                        Some((_, c)) => *c,
                        None => self.atom_code_global(a),
                    },
                    None => self.atom_code_global(a),
                };
                Some(format!("{} == {}", scr.code.as_str(), code))
            }
            Node::Var(v) => {
                if v != "_" {
                    env2.insert(v.clone(), scr.clone());
                }
                None
            }
            _ => {
                return Err(Refusal::new(
                    "4006",
                    "try..of pattern not supported".to_string(),
                ))
            }
        };
        if let Some(guard) = &cl.guard {
            for t in guard {
                let g = self.lower_guard(t, &mut env2, &HashMap::new())?;
                cond = Some(match cond {
                    Some(c) => format!("({} && {})", c, g),
                    None => g,
                });
            }
        }
        Ok((cond, env2))
    }

}
