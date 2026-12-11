//! Lists higher-order forms (split out of forms.rs in G7:
//! the file had hit the 700-line hard limit). Mirrors Python
//! _lower_lists_sum/_lower_lists_foldl and the G4
//! lists:map/filter driver.
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::value::{ type_of_value, Env };
use esa_ast::{ Code, Node, Refusal, Ty, Val, Value };

impl Translator {
    /// G12 (L10): accept a listrec / list-return out-struct value as
    /// a list value. Returns (array code, length code, element type,
    /// trace size) for a plain list Pair, or for a `{vals, n}`
    /// out-struct (spilled to a temp first, so `.vals` / `.n` attach
    /// to a variable rather than to a call expression). Returns None
    /// for anything that is not a list value.
    pub(crate) fn as_list_pair(
        &mut self,
        v: &Val,
        w: &mut Writer,
    ) -> Option<(String, String, Ty, usize)> {
        if let Ty::List(e, n) = &v.ty {
            if let Code::Pair(a, l) = &v.code {
                return Some((a.clone(), l.clone(), (**e).clone(), *n));
            }
            return None;
        }
        if let Ty::Struct(sname) = &v.ty {
            let fields = self.struct_fields(sname).ok()?;
            if fields.len() >= 2
                && fields[0].0 == "vals"
                && matches!(&fields[0].1, Ty::List(_, _))
                && fields[1].0 == "n"
                && matches!(&fields[1].1, Ty::I64)
                && fields[2..].iter().all(|(n, _)| n.starts_with("lens"))
            {
                let (et, n) = match &fields[0].1 {
                    Ty::List(e, n) => ((**e).clone(), *n),
                    _ => unreachable!(),
                };
                let tmp = self.tmp();
                w.w(&format!("let {} = {};", tmp, v.code.as_str()));
                return Some((format!("{}.vals", tmp), format!("{}.n", tmp), et, n));
            }
        }
        None
    }

    /// G12 (L10/L11a): shared by length/1 and string:len/1. A
    /// listrec out-struct value counts as a list value (via
    /// as_list_pair); anything else is refused 4012.
    pub(crate) fn lower_length_value(
        &mut self,
        v: Val,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        if matches!(v.statik, Some(Value::Bytes(_))) {
            return Err(Refusal::new("4012", "length/1 on non-list binary".to_string()));
        }
        if let Some((_, ln, _, _)) = self.as_list_pair(&v, w) {
            // G11 Item 5: the static value is only the true
            // length when the length code is a plain integer
            // literal; a runtime length (e.g. "t.n", "acc_len")
            // must not claim a static value (the type size is
            // the array size, not the runtime length).
            let static_v = ln.parse::<i64>().ok().map(Value::Int);
            return Ok(Val::new(Code::Str(ln), Ty::I64, static_v));
        }
        Err(Refusal::new("4012", "length/1 on non-list".to_string()))
    }

    pub(crate) fn lower_lists_sum(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let args = match node {
            Node::Call { args, .. } => args,
            _ => unreachable!(),
        };
        let arg = &args[0];
        if let Node::Comp { expr, gens } = arg {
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
            // G12 (L10): a listrec out-struct source is a list value too.
            let (arr, ln, et, _) = match self.as_list_pair(&srcv, w) {
                Some(p) => p,
                None => {
                    return Err(Refusal::new(
                        "4012",
                        "list value is not an array pair".to_string(),
                    ));
                }
            };
            let s = self.tmp();
            let idx = self.tmp();
            w.w(&format!("let {} = 0;", s));
            w.w(&format!("let {} = 0;", idx));
            w.open(&format!("while {} < {}", idx, ln));
            let mut env2 = env.clone();
            if let Node::Var(v) = &pat {
                if v != "_" {
                    env2.insert(
                        v.clone(),
                        Val::new(
                            Code::Str(format!("{}[{}]", arr, idx)),
                            et,
                            None,
                        ),
                    );
                }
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
            w.w(&format!("{} = {} + {};", s, s, mv.code.as_str()));
            if !conds.is_empty() {
                w.close();
            }
            w.w(&format!("{} = {} + 1;", idx, idx));
            w.close_nosemi();
            let static_v = self.ev.ev(node, &mut Env::new()).ok();
            return Ok(Val::new(Code::Str(s), Ty::I64, static_v));
        }
        let v = self.lower_expr(arg, env, w, atoms, None)?;
        // G12 (L10): a listrec out-struct argument is a list value too.
        let (arr, ln, _et, _n) = match self.as_list_pair(&v, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    "lists:sum/1 on non-list".to_string(),
                ));
            }
        };
        let s = self.tmp();
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", s));
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, ln));
        w.w(&format!("{} = {} + {}[{}];", s, s, arr, idx));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        Ok(Val::new(Code::Str(s), Ty::I64, None))
    }

    /// G15 (K4): lists:nth/2 — 1-based index into a list value
    /// (plain Pair or listrec out-struct, via as_list_pair). A
    /// static literal index outside 1..=len is refused 4012
    /// when the length is a plain integer literal (i.e. provably
    /// exact); a runtime index is lowered to a 0-based array
    /// access through a temp, guarded by a runtime bounds check
    /// (G17 K4): a dynamic index out of range panics with an esa
    /// diagnostic code instead of hitting the sa array trap
    /// unchecked (the while-loop accesses in lists:sum stay
    /// unchecked — their indices are loop-bounded by construction).
    pub(crate) fn lower_lists_nth(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let args = match node {
            Node::Call { args, .. } => args,
            _ => unreachable!(),
        };
        if args.len() != 2 {
            return Err(Refusal::new("4010", "lists:nth/2 takes 2 args".to_string()));
        }
        let idx_v = self.lower_expr(&args[0], env, w, atoms, None)?;
        let lst_v = self.lower_expr(&args[1], env, w, atoms, None)?;
        let (arr, ln, et, _n) = match self.as_list_pair(&lst_v, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    "lists:nth/2 on non-list".to_string(),
                ));
            }
        };
        if let Some(Value::Int(k)) = idx_v.statik {
            if let Ok(len) = ln.parse::<i64>() {
                if k < 1 || k > len {
                    return Err(Refusal::new(
                        "4012",
                        format!("lists:nth/2 index {} out of range 1..{}", k, len),
                    ));
                }
            } else {
                // G18 (K4): a static index with a runtime length —
                // the length is not a literal, so the range cannot be
                // checked at emit time. An index below 1 is out of
                // range for every list; otherwise check at runtime
                // (the G17 dynamic-index pattern) instead of hitting
                // the raw sa array trap unchecked.
                if k < 1 {
                    return Err(Refusal::new(
                        "4012",
                        format!("lists:nth/2 index {} out of range (must be >= 1)", k),
                    ));
                }
                let p = self.panic();
                w.w(&format!("if {} >= {} {{ panic({}); }};", k - 1, ln, p));
            }
            let code = format!("{}[{}]", arr, k - 1);
            let static_v = self.ev.ev(node, &mut Env::new()).ok();
            return Ok(Val::new(Code::Str(code), et, static_v));
        }
        let idx0 = self.tmp();
        w.w(&format!("let {} = {} - 1;", idx0, idx_v.code.as_str()));
        // G17 (K4): runtime bounds check for a dynamic index. A
        // statically-known OOB index is refused above, but a runtime
        // index (e.g. a helper param) reaches the array access
        // unchecked and the sa array trap (code=32, exe rc=160) is
        // the only signal — the discarded-value shape (q_nth_oob_stmt)
        // slipped through exactly this way (its return type is
        // renderable, unlike the value-used shapes). Check explicitly
        // and panic with an esa diagnostic code instead, so the
        // failure is attributed (same pattern as case.rs
        // non-exhaustive panic(500) and actor_mb SIM_PANIC 3001).
        // Native still differs (rc=1, function_clause) — that needs
        // a base-side Erlang-error primitive; see RESULT-gate17.
        let p = self.panic();
        w.w(&format!("if {} < 0 {{ panic({}); }};", idx0, p));
        w.w(&format!("if {} >= {} {{ panic({}); }};", idx0, ln, p));
        let code = format!("{}[{}]", arr, idx0);
        let static_v = self.ev.ev(node, &mut Env::new()).ok();
        Ok(Val::new(Code::Str(code), et, static_v))
    }

    /// Resolve the fun argument of a lists higher-order call (G4 item
    /// 3): an inline `fun(...) -> ... end`, or a `fun name/arity`
    /// capture of a single-clause named function (its body is inlined
    /// at each call site). A capture of a multi-clause function is
    /// refused 4007, as is any non-fun argument.
    fn resolve_fun_arg(
        &self,
        fun: &Node,
        arity: usize,
        fname: &str,
    ) -> Result<(Vec<Node>, Vec<Node>), Refusal> {
        match fun {
            Node::Fun { params, body } if params.len() == arity => {
                Ok((params.clone(), body.clone()))
            }
            Node::Fun { .. } => Err(Refusal::new(
                "4007",
                format!("{} needs a {}-arity fun", fname, arity),
            )),
            Node::FunRef { name, arity: a } if *a as usize == arity => {
                let key = (name.clone(), *a as usize);
                let clauses = match self.module.get_func(&key) {
                    Some(c) => c.clone(),
                    None => {
                        return Err(Refusal::new(
                            "4007",
                            format!("fun reference to unknown function {}/{}", name, a),
                        ))
                    }
                };
                if clauses.len() != 1 {
                    return Err(Refusal::new(
                        "4007",
                        "fun capture of multi-clause function not supported".to_string(),
                    ));
                }
                Ok((clauses[0].args.clone(), clauses[0].body.clone()))
            }
            Node::FunRef { .. } => Err(Refusal::new(
                "4007",
                format!("{} needs a {}-arity fun", fname, arity),
            )),
            _ => Err(Refusal::new(
                "4007",
                format!("{} with non-fun", fname),
            )),
        }
    }

    /// Result element type of a 1-arity fun applied to an element of
    /// type `et`: evaluate the body once on a dummy element of that
    /// type. Falls back to `et` when the body cannot be evaluated
    /// statically (e.g. it matches on the element's value shape).
    fn fun_result_type(&mut self, params: &[Node], body: &[Node], et: &Ty) -> Ty {
        let dummy = match et {
            Ty::I64 => Value::Int(0),
            Ty::F64 => Value::Float(0.0),
            _ => return et.clone(),
        };
        let param = match params.first() {
            Some(Node::Var(v)) if v != "_" => v.clone(),
            _ => return et.clone(),
        };
        let mut fenv = Env::new();
        fenv.insert(param, dummy);
        match self.ev.ev_body(body, &mut fenv) {
            Ok(v) => type_of_value(&v).unwrap_or_else(|_| et.clone()),
            Err(_) => et.clone(),
        }
    }

    /// The shared while-loop driver for lists:map/2 and lists:filter/2
    /// (G4 item 3): binds the fun param to the current element, lowers
    /// the fun body per element, and returns the list value plus the
    /// result element type. `collect` decides, per element, whether the
    /// element (filter) or the body value (map) is stored.
    fn lower_lists_higher_order(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        arity_name: &str,
        map: bool,
    ) -> Result<Val, Refusal> {
        let args = match node {
            Node::Call { args, .. } => args,
            _ => unreachable!(),
        };
        let (fun, lst) = (&args[0], &args[1]);
        let (params, body) = self.resolve_fun_arg(fun, 1, arity_name)?;
        let param = match &params[0] {
            Node::Var(v) => v.clone(),
            _ => {
                return Err(Refusal::new(
                    "4007",
                    format!("{} fun param must be a var", arity_name),
                ))
            }
        };
        let lv = self.lower_expr(lst, env, w, atoms, None)?;
        // G12 (L10): a listrec out-struct source is a list value too.
        let (arr, ln, et, n) = match self.as_list_pair(&lv, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    format!("{} on non-list", arity_name),
                ))
            }
        };
        // Result element type: map transforms it, filter keeps it.
        let ret_et = if map {
            self.fun_result_type(&params, &body, &et)
        } else {
            et.clone()
        };
        let zero = match ret_et {
            Ty::I64 => "0",
            Ty::F64 => "0.0",
            Ty::Bool => "false",
            _ => {
                return Err(Refusal::new(
                    "4012",
                    format!("{} result type not supported", arity_name),
                ))
            }
        };
        let out = self.tmp();
        let cnt = self.tmp();
        let idx = self.tmp();
        w.w(&format!(
            "let {} = {};",
            out,
            crate::nest_pair::repeat_array(zero, n)
        ));
        w.w(&format!("let {} = 0;", cnt));
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, ln));
        let mut env2 = env.clone();
        if param != "_" {
            env2.insert(
                param.clone(),
                Val::new(Code::Str(format!("{}[{}]", arr, idx)), et, None),
            );
        }
        for e in &body[..body.len() - 1] {
            self.lower_expr(e, &mut env2, w, atoms, None)?;
        }
        let last = self.lower_expr(&body[body.len() - 1], &mut env2, w, atoms, None)?;
        // G12 (L9): the result element type was inferred from a dummy
        // element; if the lowered body actually has a different known
        // scalar type, the result type depends on the element value
        // (e.g. a guard-dispatched helper returning int for some
        // values and float for others). A mixed native list cannot be
        // held in one homogeneous array, so refuse loudly instead of
        // emitting code the base type-checker rejects.
        if map
            && matches!(last.ty, Ty::I64 | Ty::F64 | Ty::Bool)
            && last.ty != ret_et
        {
            return Err(Refusal::new(
                "4012",
                format!(
                    "lists:map/2 fun body return type depends on element value (dummy element gives {:?}, body lowers as {:?})",
                    ret_et, last.ty
                ),
            ));
        }
        if !matches!(last.code, Code::Str(_)) {
            return Err(Refusal::new(
                "4012",
                format!("{} fun body value is not a scalar", arity_name),
            ));
        }
        if map {
            w.w(&format!("{}[{}] = {};", out, cnt, last.code.as_str()));
            w.w(&format!("{} = {} + 1;", cnt, cnt));
        } else {
            w.open(&format!("if {}", last.code.as_str()));
            w.w(&format!("{}[{}] = {}[{}];", out, cnt, arr, idx));
            w.w(&format!("{} = {} + 1;", cnt, cnt));
            w.close();
        }
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        let static_v = self.ev.ev(node, &mut Env::new()).ok();
        Ok(Val::new(
            Code::Pair(out, cnt),
            Ty::List(Box::new(ret_et), n),
            static_v,
        ))
    }

    pub(crate) fn lower_lists_map(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        if let Some(literal) = self.exact_literal_list_map(node) {
            return self.lower_list(&literal, env, w, atoms, None);
        }
        self.lower_lists_higher_order(node, env, w, atoms, "lists:map/2", true)
    }

    pub(crate) fn lower_lists_filter(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        self.lower_lists_higher_order(node, env, w, atoms, "lists:filter/2", false)
    }

    pub(crate) fn lower_lists_foldl(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let args = match node {
            Node::Call { args, .. } => args,
            _ => unreachable!(),
        };
        let (fun, acc, lst) = (&args[0], &args[1], &args[2]);
        // G4 item 3: foldl also accepts a `fun name/arity` capture now.
        let (params, body) = self.resolve_fun_arg(fun, 2, "lists:foldl/3")?;
        let lv = self.lower_expr(lst, env, w, atoms, None)?;
        // G12 (L10): a listrec out-struct source is a list value too.
        let (arr, ln, et, _n) = match self.as_list_pair(&lv, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    "lists:foldl/3 on non-list".to_string(),
                ));
            }
        };
        let av = self.lower_expr(acc, env, w, atoms, None)?;
        let accv = self.tmp();
        let idx = self.tmp();
        w.w(&format!("let {} = {};", accv, av.code.as_str()));
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, ln));
        let mut env2 = env.clone();
        if let Node::Var(v) = &params[0] {
            if v != "_" {
                env2.insert(
                    v.clone(),
                    Val::new(Code::Str(accv.clone()), av.ty.clone(), None),
                );
            }
        }
        if let Node::Var(v) = &params[1] {
            if v != "_" {
                env2.insert(
                    v.clone(),
                    Val::new(
                        Code::Str(format!("{}[{}]", arr, idx)),
                        et,
                        None,
                    ),
                );
            }
        }
        for e in &body[..body.len() - 1] {
            self.lower_expr(e, &mut env2, w, atoms, None)?;
        }
        let last = self.lower_expr(&body[body.len() - 1], &mut env2, w, atoms, None)?;
        w.w(&format!("{} = {};", accv, last.code.as_str()));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        let static_v = self.ev.ev(node, &mut Env::new()).ok();
        Ok(Val::new(Code::Str(accv), av.ty, static_v))
    }

    /// G12 (L11a): string:concat/2 — runtime append of two char
    /// lists. Both sides must lower as list values with the same
    /// element type, and that type must be I64 (chars). The output
    /// array is sized by the trace sizes; only the runtime lengths
    /// are copied, so dynamic lists work too.
    pub(crate) fn lower_string_concat(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let args = match node {
            Node::Call { args, .. } => args,
            _ => unreachable!(),
        };
        if args.len() != 2 {
            return Err(Refusal::new(
                "4010",
                "string:concat/2 takes 2 args".to_string(),
            ));
        }
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        let b = self.lower_expr(&args[1], env, w, atoms, None)?;
        let (arr_a, len_a, et_a, n_a) = match self.as_list_pair(&a, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    "string:concat/2 on non-list".to_string(),
                ));
            }
        };
        let (arr_b, len_b, et_b, n_b) = match self.as_list_pair(&b, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    "string:concat/2 on non-list".to_string(),
                ));
            }
        };
        if et_a != et_b || !matches!(et_a, Ty::I64) {
            return Err(Refusal::new(
                "4012",
                "string:concat/2 needs two char lists".to_string(),
            ));
        }
        let out = self.tmp();
        let idx = self.tmp();
        w.w(&format!(
            "let {} = {};",
            out,
            crate::nest_pair::repeat_array("0", n_a + n_b)
        ));
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, len_a));
        w.w(&format!("{}[{}] = {}[{}];", out, idx, arr_a, idx));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        w.w(&format!("{} = 0;", idx));
        w.open(&format!("while {} < {}", idx, len_b));
        w.w(&format!(
            "{}[{} + {}] = {}[{}];",
            out, len_a, idx, arr_b, idx
        ));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        let static_v = self.ev.ev(node, &mut Env::new()).ok();
        Ok(Val::new(
            Code::Pair(out, format!("({} + {})", len_a, len_b)),
            Ty::List(Box::new(et_a), n_a + n_b),
            static_v,
        ))
    }
}
