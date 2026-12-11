//! Expression lowering (mirrors Python Translator.lower_expr and
//! _lower_list/_lower_binop/_lower_call/_lower_local_call/_build_struct
//! plus _bind_pattern/_bind_bin_pattern/_bind_bin_segments/_lower_bin/
//! _lower_comp/_lower_lists_sum/_lower_lists_foldl/_lower_send/_lower_try).
use crate::{ Translator, Writer };
use esa_ast::value::{ atom, Env };
use esa_ast::{ Code, Node, Refusal, Ty, Val, Value };
use esa_ast::ty::{ float_lit, py_repr_f64 };
use std::collections::HashMap;

/// Lowering environment: Erlang var name -> lowered value.
pub type VEnv = HashMap<String, Val>;

/// Python str() of an evaluator value (used for cons tails).
pub(crate) fn py_str_value(v: &Value) -> Result<String, Refusal> {
    Ok(match v {
        Value::Int(n) => n.to_string(),
        Value::Float(f) => py_repr_f64(*f),
        Value::Atom(a) => format!("('atom', '{}')", a),
        Value::Tuple(items) => {
            let inner = items.iter().map(py_str_value).collect::<Result<Vec<_>, _>>()?;
            format!("('tuple', [{}])", inner.join(", "))
        }
        Value::List(items) => {
            let inner = items.iter().map(py_str_value).collect::<Result<Vec<_>, _>>()?;
            format!("[{}]", inner.join(", "))
        }
        Value::Bytes(bs) => {
            // No Bytes literal exists in SLA. Render a bytes_push chain.
            let mut s = "bytes_new()".to_string();
            for b in bs {
                s = format!("bytes_push(&{}, {})", s, b);
            }
            s
        }
        Value::Fun(_, _, _) => "<fun>".to_string(),
        Value::Map(_) => {
            return Err(Refusal::new("4012", "map requires a MapOut layout".to_string()));
        }
    })
}


/// G19 (Item 6): render a list element's code as an inline array
/// element. A nested list, a string, or a static binary has a Pair
/// code (its array literal) — calling as_str() on it panicked the
/// emitter (e.g. ["a", "b"] and [[1, 2], [3, 4]] crashed with
/// "Val.code is not a plain string"). A byte-slice element has no
/// inline form and is refused loudly.
pub(crate) fn elem_code(e: &Val) -> Result<String, Refusal> {
    match &e.code {
        Code::Str(s) => Ok(s.clone()),
        Code::Pair(arr, _) => Ok(arr.clone()),
        Code::Slice(..) => Err(Refusal::new(
            "4012",
            "list element has no array form".to_string(),
        )),
    }
}

impl Translator {
    pub(crate) fn with_eager_value_calls<R>(&mut self, lower: impl FnOnce(&mut Self) -> R) -> R {
        if self.mb_uses || !self.spawn_map.is_empty() {
            return lower(self);
        }
        let previous = std::mem::replace(&mut self.eager_value_calls, true);
        let result = lower(self);
        self.eager_value_calls = previous;
        result
    }

    pub(crate) fn lower_match_rhs(
        &mut self,
        pat: &Node,
        expr: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        // A plain variable match already evaluates its RHS in Erlang.
        // An effectful call must not be deferred to a future use
        // of the variable, or replayed for each use in an io:format list.
        if matches!(pat, Node::Var(_)) {
            self.with_eager_value_calls(|tr| tr.lower_expr(expr, env, w, atoms, None))
        } else {
            self.lower_expr(expr, env, w, atoms, None)
        }
    }

    fn has_source_call(&self, node: &Node) -> bool {
        match node {
            // Constructing a function value does not run its body.
            Node::Fun { .. } | Node::FunRef { .. } => false,
            Node::Call { module: None, name, args }
                if self.has_fn(&(name.clone(), args.len())) => true,
            _ => crate::node_children(node).iter().any(|child| self.has_source_call(child)),
        }
    }

    pub(crate) fn evaluate_folded_calls(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<(), Refusal> {
        // Using a known rendering or predicate cannot discard calls
        // in the source expression that computed the known value.
        if self.eager_value_calls && self.has_source_call(node) {
            let v = self.lower_expr(node, env, w, atoms, None)?;
            if let Code::Str(code) = &v.code {
                self.materialize(code, w);
            }
        }
        Ok(())
    }

    pub fn tmp(&mut self) -> String {
        self.tmp_n += 1;
        format!("t{}", self.tmp_n)
    }

    pub fn atom_code_global(&mut self, name: &str) -> i64 {
        if let Some((_, c)) = self.global_atoms.iter().find(|(n, _)| n == name) {
            return *c;
        }
        let c = self.global_atoms.len() as i64 + 1;
        self.global_atoms.push((name.to_string(), c));
        c
    }

    /// G50 (B): rewrite a static char-list operand to Bytes when the
    /// other side is a record string-field access (element/2 into a
    /// Rec_* struct). The field is stored as Bytes (lower_record_field)
    /// but semantically IS the char list, so `P#person.name == "Ann"`
    /// must compare contents, not fold by term order (Bytes vs List is
    /// never equal there — @test came out literal `false` while the
    /// static value is true). The rewrite lets the bytes_eq path apply.
    /// A BinStr record field is also Bytes-stored and compares by
    /// content too (edge shape, no probe; see RESULT §4). Non-Rec
    /// tuples, dynamic lists and non-printable lists fall through.
    pub(crate) fn record_field_bytes_operand(
        &mut self,
        node: &Node,
        field: &Val,
        other: &mut Val,
        env: &VEnv,
        w: &mut Writer,
    ) -> Result<(), Refusal> {
        if field.ty != Ty::Bytes {
            return Ok(());
        }
        let tuple_node = match node {
            Node::Call { module, name, args, .. }
                if name == "element" && args.len() == 2
                    && (module.is_none() || module.as_deref() == Some("erlang")) =>
            {
                &args[1]
            }
            _ => return Ok(()),
        };
        let is_rec = if self.record_tuple_def(tuple_node).is_some() {
            true
        } else if let Node::Var(vname) = tuple_node {
            matches!(
                env.get(vname).map(|v| &v.ty),
                Some(Ty::Struct(s)) if s.starts_with("Rec_")
            )
        } else {
            false
        };
        if !is_rec {
            return Ok(());
        }
        if let Some(Value::List(items)) = &other.statik {
            if items.iter().all(|x| {
                matches!(x, Value::Int(n) if (32..=126).contains(n))
            }) {
                let bytes: Vec<u8> = items
                    .iter()
                    .map(|x| if let Value::Int(n) = x { *n as u8 } else { 0 })
                    .collect();
                let t = self.bytes_from_static(&Value::List(items.clone()), w)?;
                *other = Val::new(
                    Code::Str(t),
                    Ty::Bytes,
                    Some(Value::Bytes(bytes)),
                );
            }
        }
        Ok(())
    }

    pub fn lower_expr(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        want: Option<&Ty>,
    ) -> Result<Val, Refusal> {
        match node {
            Node::Acc => Ok(Val::new(Code::Str("acc".to_string()), Ty::Unknown, None)),
            Node::Int(n) => Ok(Val::new(
                Code::Str(n.to_string()),
                Ty::I64,
                Some(Value::Int(*n)),
            )),
            Node::Float(f) => Ok(Val::new(
                Code::Str(float_lit(*f)),
                Ty::F64,
                Some(Value::Float(*f)),
            )),
            Node::Atom(name) => {
                if name == "true" {
                    return Ok(Val::new(
                        Code::Str("true".to_string()),
                        Ty::Bool,
                        Some(atom("true")),
                    ));
                }
                if name == "false" {
                    return Ok(Val::new(
                        Code::Str("false".to_string()),
                        Ty::Bool,
                        Some(atom("false")),
                    ));
                }
                if let Some(table) = atoms {
                    if let Some((_, c)) = table.iter().find(|(n, _)| n == name) {
                        return Ok(Val::new(
                            Code::Str(c.to_string()),
                            Ty::Atom,
                            Some(atom(name)),
                        ));
                    }
                }
                // G11 Item 2/5: an atom value with no local code
                // table (e.g. an element of a list a function
                // returns, like sentence()'s words) takes the
                // GLOBAL atom code — the only numbering shared
                // across functions (the actor-message precedent).
                // Consumers compare it the same way: list-pattern
                // literal heads and `==` both read the global
                // code, so the value round-trips. A case pattern
                // on a plain atom still uses the enclosing
                // function's input table (known limitation, see
                // RESULT-gate11.md).
                let c = self.atom_code_global(name);
                Ok(Val::new(
                    Code::Str(c.to_string()),
                    Ty::Atom,
                    Some(atom(name)),
                ))
            }
            Node::Var(v) => env
                .get(v)
                .cloned()
                .ok_or_else(|| Refusal::new("4011", format!("unbound variable {}", v))),
            Node::Str(s) => {
                let vals: Vec<Value> = s.chars().map(|c| Value::Int(c as i64)).collect();
                let mut parts: Vec<String> = vals
                    .iter()
                    .map(|v| match v {
                        Value::Int(n) => n.to_string(),
                        _ => unreachable!(),
                    })
                    .collect();
                // G42 (C): a string literal passed to a list
                // parameter pads up to the wanted size (D2: the
                // callee declares the traced size; the length
                // string stays the true length and the padded
                // slots are dead -- the lower_list precedent).
                if let Some(Ty::List(wet, wn)) = want {
                    if **wet == Ty::I64 && *wn > vals.len() {
                        for _ in vals.len()..*wn {
                            parts.push("0".to_string());
                        }
                    }
                }
                // G48: an empty string literal renders as `[]`, which
                // the sa checker cannot type (q_str_empty); emit the
                // repeat form `[0; 0]` (Q4-i64 probe-verified: this
                // literal is typed List(I64, len)). Non-empty literals
                // are unchanged; the G42 padding above already filled
                // `parts` when a size was wanted.
                let arr = if parts.is_empty() {
                    "[0; 0]".to_string()
                } else {
                    format!("[{}]", parts.join(", "))
                };
                Ok(Val::new(
                    Code::Pair(arr, vals.len().to_string()),
                    Ty::List(Box::new(Ty::I64), vals.len()),
                    Some(Value::List(vals)),
                ))
            }
            Node::Tuple(_) => {
                // G14 (C3): a record construction tuple lowers to
                // its Rec_<name> struct literal (see records.rs).
                if self.record_tuple_def(node).is_some() {
                    return self.lower_record_tuple(node, env, w, atoms);
                }
                if let Some(Ty::Struct(name)) = want {
                    let name = name.clone();
                    return self.build_struct(node, env, w, &name);
                }
                Err(Refusal::new(
                    "4012",
                    "tuple literal without a target struct".to_string(),
                ))
            }
            Node::List { .. } => self.lower_list(node, env, w, atoms, want),
            Node::Bin { .. } => self.lower_bin(node, env, w),
            Node::BinOp { op, l, r } => {
                self.lower_binop(op, l, r, env, w, atoms)
            }
            Node::UnOp { op, e } => {
                let v = self.lower_expr(e, env, w, atoms, None)?;
                match op.as_str() {
                    "-" => {
                        let static_neg = match &v.statik {
                            Some(Value::Int(n)) => Some(Value::Int(-n)),
                            Some(Value::Float(f)) => Some(Value::Float(-f)),
                            _ => None,
                        };
                        if v.ty == Ty::F64 {
                            Ok(Val::new(
                                Code::Str(format!("(-{})", v.code.as_str())),
                                Ty::F64,
                                static_neg,
                            ))
                        } else {
                            Ok(Val::new(
                                Code::Str(format!("(-{})", v.code.as_str())),
                                Ty::I64,
                                static_neg,
                            ))
                        }
                    }
                    "not" => Ok(Val::new(
                        Code::Str(format!("(!{})", v.code.as_str())),
                        Ty::Bool,
                        None,
                    )),
                    _ => Err(Refusal::new("4012", "bad unary op".to_string())),
                }
            }
            Node::Call { .. } => self.lower_call(node, env, w, atoms),
            Node::Match { pat, expr } => {
                let v = self.lower_match_rhs(pat, expr, env, w, atoms)?;
                self.match_value(pat, v, env, w, atoms)
            }
            Node::Case { .. } => Err(Refusal::new(
                "4012",
                "case in expression position is only supported as a match right-hand side (G14)".to_string(),
            )),
            Node::Comp { .. } => self.lower_comp(node, env, w, atoms),
            Node::Begin { body } => {
                let mut v: Option<Val> = None;
                for e in body {
                    v = Some(self.lower_expr(e, env, w, atoms, None)?);
                }
                v.ok_or_else(|| Refusal::new("4012", "empty begin".to_string()))
            }
            Node::Fun { params, body } => {
                // G13 (C7): a fun value. Its body is lowered when
                // the fun is applied (see lower_call); here it is
                // only a static value. The captured env records the
                // static values visible at the definition site.
                let mut fenv = Env::new();
                for (k, v) in env.iter() {
                    if let Some(sv) = &v.statik {
                        fenv.insert(k.clone(), sv.clone());
                    }
                }
                Ok(Val::new(
                    Code::Str(String::new()),
                    Ty::Unknown,
                    Some(Value::Fun(params.clone(), body.clone(), fenv)),
                ))
            }
            Node::FunRef { name, arity } => {
                // G13 (C7): `fun name/arity` as a value resolves to
                // the named function's single clause (the same rule
                // as the higher-order resolve_fun_arg); a
                // multi-clause or unknown function is 4007.
                let key = (name.clone(), *arity as usize);
                let clauses = match self.module.get_func(&key) {
                    Some(c) => c.clone(),
                    None => {
                        return Err(Refusal::new(
                            "4007",
                            format!("fun reference to unknown function {}/{}", name, arity),
                        ))
                    }
                };
                if clauses.len() != 1 {
                    return Err(Refusal::new(
                        "4007",
                        "fun capture of multi-clause function not supported".to_string(),
                    ));
                }
                let mut fenv = Env::new();
                for (k, v) in env.iter() {
                    if let Some(sv) = &v.statik {
                        fenv.insert(k.clone(), sv.clone());
                    }
                }
                Ok(Val::new(
                    Code::Str(String::new()),
                    Ty::Unknown,
                    Some(Value::Fun(
                        clauses[0].args.clone(),
                        clauses[0].body.clone(),
                        fenv,
                    )),
                ))
            }
            Node::Send { .. } => self.lower_send(node, env, w, atoms),
            Node::Receive { .. } => Err(Refusal::new(
                "3002",
                "receive outside actor lowering".to_string(),
            )),
            Node::Try { .. } => self.lower_try(node, env, w, atoms),
            Node::BinStr(_) => Err(Refusal::new("4012", "cannot lower binstr".to_string())),
            Node::BinSeg { .. } => Err(Refusal::new("4012", "cannot lower binseg".to_string())),
        }
    }


}
