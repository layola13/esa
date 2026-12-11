//! Call lowering (split out of expr.rs, G13 C7): lower_call —
//! local/remote/fun-var calls, the spawn_link arm, and the
//! maps/BIF dispatch — plus zero_lit. lower_expr/lower_list/
//! lower_binop stay in expr.rs.

use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::{ BinSize, Code, FnKey, Node, Refusal, Ty, Val, Value };
use std::collections::HashMap;

/// Literal terms (including the parser's desugared map literal) can
/// be classified without materializing their layout. Other operands
/// may have effects or fail, and must be lowered normally.
fn is_literal_term(node: &Node) -> bool {
    match node {
        Node::Int(_) | Node::Float(_) | Node::Atom(_) | Node::Str(_) | Node::BinStr(_) => true,
        Node::Tuple(items) | Node::List { items, tail: None } | Node::Bin { segs: items } => {
            items.iter().all(is_literal_term)
        }
        Node::BinSeg { e, size: BinSize::None | BinSize::Lit(_), .. } => is_literal_term(e),
        // A fun body is not evaluated by constructing the function term.
        Node::Fun { .. } | Node::FunRef { .. } => true,
        Node::Call { module, name, args } if module.as_deref() == Some("maps")
            && name == "from_list" && args.len() == 1 => is_literal_term(&args[0]),
        _ => false,
    }
}

impl Translator {
    pub(crate) fn lower_call(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (module, name, args) = match node {
            Node::Call { module, name, args } => (module, name, args),
            _ => unreachable!(),
        };
        if module.as_deref() == Some("io") && name == "format" {
            return Err(Refusal::new(
                "4012",
                "io:format handled by print lowering".to_string(),
            ));
        }
        if module.as_deref() == Some("lists") && name == "sum" {
            return self.lower_lists_sum(node, env, w, atoms);
        }
        // G15 (K4): lists:nth/2 — 1-based index into a list value.
        if module.as_deref() == Some("lists") && name == "nth" {
            return self.lower_lists_nth(node, env, w, atoms);
        }
        if module.as_deref() == Some("lists") && name == "foldl" {
            return self.lower_lists_foldl(node, env, w, atoms);
        }
        if module.as_deref() == Some("lists") && name == "map" {
            return self.lower_lists_map(node, env, w, atoms);
        }
        if module.as_deref() == Some("lists") && name == "filter" {
            return self.lower_lists_filter(node, env, w, atoms);
        }
        // G12 (L11a): string:len/1 is length/1 on the char list;
        // string:concat/2 is a runtime append of two char lists.
        if module.as_deref() == Some("string") && name == "len" {
            if args.len() != 1 {
                return Err(Refusal::new(
                    "4010",
                    "string:len/1 takes 1 arg".to_string(),
                ));
            }
            let v = self.lower_expr(&args[0], env, w, atoms, None)?;
            return self.lower_length_value(v, w);
        }
        if module.as_deref() == Some("string") && name == "concat" {
            return self.lower_string_concat(node, env, w, atoms);
        }
        // G13 (K2): maps:* remote calls (maps.rs). Returns the
        // 4010 for an unknown maps function; anything else is
        // handled there.
        if module.as_deref() == Some("maps") {
            return self.lower_maps_call(node, name, args, env, w, atoms);
        }
        // G13 (C1-C4): erlang/lists/string BIFs. Returns None for
        // other remote calls (the generic refusal below).
        if let Some(r) = self.lower_bif(module.as_deref(), name, node, args, env, w, atoms) {
            return r;
        }
        if module.is_some() {
            return Err(Refusal::new(
                "4010",
                format!(
                    "unsupported remote call {}:{}/{}",
                    module.as_ref().unwrap(),
                    name,
                    args.len()
                ),
            ));
        }
        if name == "length" {
            let v = self.lower_expr(&args[0], env, w, atoms, None)?;
            return self.lower_length_value(v, w);
        }
        if name == "byte_size" {
            if args.len() != 1 {
                return Err(Refusal::new("4012", "byte_size/1 takes exactly one argument".to_string()));
            }
            let v = self.lower_expr(&args[0], env, w, atoms, None)?;
            if let (Code::Pair(_, _), Some(Value::Bytes(bytes))) = (&v.code, &v.statik) {
                let n = bytes.len() as i64;
                return Ok(Val::new(Code::Str(n.to_string()), Ty::I64, Some(Value::Int(n))));
            }
            if v.ty == Ty::Bytes {
                return Ok(Val::new(
                    Code::Str(format!("bytes_len(&{})", v.code.as_str())),
                    Ty::I64,
                    None,
                ));
            }
            if let Ty::ByteSlice(_, _) = v.ty {
                let ln = match &v.code {
                    Code::Slice(_, _, ln) => ln.clone(),
                    _ => unreachable!(),
                };
                return Ok(Val::new(Code::Str(ln), Ty::I64, None));
            }
            return Err(Refusal::new(
                "4012",
                "byte_size/1 on non-binary".to_string(),
            ));
        }
        if name == "binary_to_list" {
            if args.len() != 1 {
                return Err(Refusal::new("4012", "binary_to_list/1 takes exactly one argument".to_string()));
            }
            let mut v = self.lower_expr(&args[0], env, w, atoms, None)?;
            if let Ty::ByteSlice(_, len_opt) = v.ty {
                let (arr, off, ln) = match &v.code {
                    Code::Slice(a, o, l) => (a.clone(), o.clone(), l.clone()),
                    _ => unreachable!(),
                };
                let len = len_opt.ok_or_else(|| {
                    Refusal::new("4012", "binary_to_list/1 on unsupported value".to_string())
                })?;
                let parts: Vec<String> = (0..len)
                    .map(|i| format!("{}[{} + {}]", arr, off, i))
                    .collect();
                return Ok(Val::new(
                    Code::Pair(format!("[{}]", parts.join(", ")), ln),
                    Ty::List(Box::new(Ty::I64), len),
                    v.statik.clone(),
                ));
            }
            if let (Code::Pair(_, _), Some(Value::Bytes(bytes))) = (&v.code, &v.statik) {
                v.statik = Some(Value::List(bytes.iter().map(|&b| Value::Int(b as i64)).collect()));
                return Ok(v);
            }
            return Err(Refusal::new(
                "4012",
                "binary_to_list/1 needs a supported binary value".to_string(),
            ));
        }
        // G14 (C7): the five guard predicates in guard_type_pred
        // are usable in expression position too (Erlang allows
        // is_list/is_tuple/is_atom/is_function/is_map as ordinary
        // expressions). The guard lowering decides purely from the
        // argument's type/static value, so it lowers identically
        // here; an unknown variable is still refused 4011 loudly.
        // G15 (K9): is_integer/is_float/is_number join them —
        // guard_type_pred now has their arms (a dual-slot param
        // is bound per-clause in env, so the test reads the
        // clause's own guard; a bare fun literal is answered
        // directly). G16 (K9): is_binary joins them too — a Bytes
        // value (binary literal or Bytes-typed variable) is true,
        // a char list (a string literal) is false; the tracer
        // carries the Bytes/char-list distinction in the type
        // (Ty::Bytes vs Ty::List) and in the static value.
        if module.is_none()
            && matches!(
                name.as_str(),
                "is_list"
                    | "is_tuple"
                    | "is_atom"
                    | "is_function"
                    | "is_map"
                    | "is_integer"
                    | "is_float"
                    | "is_number"
                    | "is_binary"
            )
        {
            if args.len() != 1 {
                return Err(Refusal::new(
                    "4012",
                    format!("{}/1 takes exactly one argument", name),
                ));
            }
            let arg = &args[0];
            let r = if name == "is_map" && !matches!(arg, Node::Var(_)) && !is_literal_term(arg) {
                let v = self.lower_expr(arg, env, w, atoms, None)?;
                // A scalar call may still be represented as an inline
                // expression. Evaluate it before folding the type check.
                match &v.code {
                    Code::Str(s) => { self.materialize(s, w); }
                    Code::Pair(a, n) => { self.materialize(a, w); self.materialize(n, w); }
                    Code::Slice(a, off, n) => {
                        self.materialize(a, w); self.materialize(off, w); self.materialize(n, w);
                    }
                }
                if matches!(v.ty, Ty::Union(..)) {
                    self.union_type_pred(name, &v)?
                } else if v.ty == Ty::Unknown {
                    return Err(Refusal::new("4011", "is_map/1 on an unknown type".to_string()));
                } else {
                    self.is_map_out_ty(&v.ty).to_string()
                }
            } else {
                // During ordered value lowering, a predicate folded
                // from the known argument still evaluates its source calls.
                self.evaluate_folded_calls(arg, env, w, atoms)?;
                self.guard_type_pred(name, arg, env, &HashMap::new())?
            };
            let statik = matches!(r.as_str(), "true" | "false")
                .then(|| Value::Atom(r.clone()));
            return Ok(Val::new(Code::Str(r), Ty::Bool, statik));
        }
        if name == "self" {
            return Err(Refusal::new(
                "3002",
                "self() outside actor lowering".to_string(),
            ));
        }
        if name == "spawn" {
            return Err(Refusal::new(
                "3002",
                "spawn handled by actor lowering".to_string(),
            ));
        }
        // G13 (C9): spawn_link is handled by the actor lowering
        // exactly like spawn.
        if name == "spawn_link" {
            return Err(Refusal::new(
                "3002",
                "spawn_link handled by actor lowering".to_string(),
            ));
        }
        // G5: link/monitor/trap_exit/exit (main/0 straight-line
        // only; collect_mb refuses every other placement, 3004).
        // Inside a round body exit/1 is skipped by lower_mb_round
        // (its status is the clause exit status), so reaching here
        // in a round is a nested exit -> 3004 via clause_exit_status
        // pre-scan; here it can only be main/0 -> 4009.
        if module.is_none() {
            match name.as_str() {
                "link" | "unlink" | "monitor" | "demonitor" | "process_flag" => {
                    return self.lower_link_family(name, args, env, w);
                }
                "exit" => {
                    if self.mb_in_round {
                        return Ok(Val::new(
                            Code::Str("0".to_string()),
                            Ty::I64,
                            Some(Value::Int(0)),
                        ));
                    }
                    return Err(Refusal::new(
                        "4009",
                        "exit/1 only in actor server body".to_string(),
                    ));
                }
                _ => {}
            }
        }
        // G13 (C7): a call to a variable holding a fun inlines the
        // fun body (params bound to the lowered args, body lowered
        // as a synthetic begin in the cloned env). A bound non-fun
        // value called as a function is 4007; an unbound name falls
        // through to the module lookup below (4011 when unknown).
        // (Variable names are capitalised, function names are not,
        // so a fun variable can never shadow a local function.)
        if module.is_none() {
            if let Some(fv) = env.get(name.as_str()).cloned() {
                if let Some(Value::Fun(params, body, _fenv)) = &fv.statik {
                    if params.len() != args.len() {
                        return Err(Refusal::new(
                            "4007",
                            "fun arity mismatch".to_string(),
                        ));
                    }
                    let mut env2 = env.clone();
                    for (p, a) in params.iter().zip(args.iter()) {
                        let av = self.lower_expr(a, &mut env2, w, atoms, None)?;
                        self.bind_pattern(p, &av, &mut env2, w, atoms)?;
                    }
                    let body_node = Node::Begin {
                        body: body.clone(),
                    };
                    return self.lower_expr(&body_node, &mut env2, w, atoms, None);
                }
                return Err(Refusal::new(
                    "4007",
                    "calling a non-fun value".to_string(),
                ));
            }
        }
        let key: FnKey = (name.clone(), args.len());
        if !self.has_fn(&key) {
            return Err(Refusal::new(
                "4011",
                format!("unknown function {}/{}", name, args.len()),
            ));
        }
        // G14 (C2): calling a link-helper from main/0 applies its
        // link bookkeeping at the call site (the helper body only
        // produces values; see lower_link_family). The @test replay
        // runs with mb_in_main set, so it applies identically.
        if self.mb_in_main {
            self.apply_link_helper(&key, args)?;
        }
        let info = self.fn_info(&key).clone();
        let arg_pairs: Vec<(usize, Node)> =
            args.iter().enumerate().map(|(j, a)| (j, a.clone())).collect();
        self.lower_local_call(&info, &arg_pairs, env, w, atoms)
    }

    /// G14 (C2): apply a link-helper's bookkeeping at a main/0
    /// call site. For each link parameter, the actual argument
    /// (validated by collect_mb to be a spawn pid variable) is
    /// recorded in the main link/monitor tables: link/unlink
    /// update mb_links, monitor records its pre-assigned table
    /// id in mb_mons (the same id the helper body returns).
    pub(crate) fn apply_link_helper(
        &mut self,
        key: &FnKey,
        args: &[Node],
    ) -> Result<(), Refusal> {
        let Some(params) = self.link_params.get(key).cloned() else {
            return Ok(());
        };
        for p in &params {
            let v = match args.get(p.idx) {
                Some(Node::Var(v)) => v.clone(),
                _ => {
                    return Err(Refusal::new(
                        "3004",
                        format!(
                            "link helper argument {} must be a spawn pid variable",
                            p.idx
                        ),
                    ));
                }
            };
            match p.kind.as_str() {
                "link" => {
                    if !self.mb_links.contains(&v) {
                        self.mb_links.push(v);
                    }
                }
                "unlink" => {
                    if let Some(pos) = self.mb_links.iter().position(|t| *t == v) {
                        self.mb_links.remove(pos);
                    }
                }
                "monitor" => {
                    let id = p.id.ok_or_else(|| {
                        Refusal::new(
                            "3004",
                            "monitor helper has no ref id".to_string(),
                        )
                    })?;
                    self.mb_mons.push((v, "process".to_string(), id));
                }
                _ => unreachable!(),
            }
        }
        Ok(())
    }

    pub(crate) fn zero_lit(&self, t: &Ty) -> String {
        if *t == Ty::F64 {
            "0.0".to_string()
        } else if *t == Ty::Bool {
            "false".to_string()
        } else {
            "0".to_string()
        }
    }
}
