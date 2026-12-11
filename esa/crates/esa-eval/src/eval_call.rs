//! The evaluator's call arm (split out of eval.rs, G13):
//! ev_call — local/remote calls, BIFs, guard predicates and
//! the lists/string/maps dispatch. The core ev/ev_body/ev_guard
//! and the arithmetic helpers stay in eval.rs.

use crate::ev_match;
use esa_ast::value::{as_f64, atom, ev_num, type_of_value, Env};
use esa_ast::ty::join_types;
use esa_ast::{FnKey, Node, Ty, Value};
use crate::eval::refusal;
use crate::eval::{EvalResult, Evaluator, EVAL_MAX_DEPTH};
use crate::eval::trace_ty;

impl Evaluator {
    pub fn ev_call(&mut self, node: &Node, env: &mut Env) -> EvalResult<Value> {
        let (module, name, args) = match node {
            Node::Call { module, name, args } => (module.clone(), name.clone(), args.clone()),
            _ => unreachable!(),
        };
        let mut arg_vals = Vec::new();
        for a in &args {
            arg_vals.push(self.ev(a, env)?);
        }
        if module.is_none() {
            match name.as_str() {
                "is_integer" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::Int(_)) { "true" } else { "false" },
                    ))
                }
                "is_float" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::Float(_)) { "true" } else { "false" },
                    ))
                }
                // G15 (K9): is_number/1 — true for integers and floats.
                "is_number" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::Int(_) | Value::Float(_)) {
                            "true"
                        } else {
                            "false"
                        },
                    ))
                }
                "is_atom" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::Atom(_)) { "true" } else { "false" },
                    ))
                }
                "is_list" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::List(_)) { "true" } else { "false" },
                    ))
                }
                "is_tuple" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::Tuple(_)) { "true" } else { "false" },
                    ))
                }
                "is_binary" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::Bytes(_)) { "true" } else { "false" },
                    ))
                }
                "is_map" if arg_vals.len() == 1 => {
                    return Ok(atom(if matches!(&arg_vals[0], Value::Map(_)) {
                        "true"
                    } else {
                        "false"
                    }));
                }
                // G13 (C5): is_function as a guard/BIF.
                "is_function" => {
                    return Ok(atom(
                        if matches!(arg_vals[0], Value::Fun(..)) { "true" } else { "false" },
                    ))
                }
                // G13 (C2): numeric BIFs.
                "abs" => {
                    let v = ev_num(&arg_vals[0])?;
                    return Ok(match v {
                        Value::Int(n) => match n.checked_abs() {
                            Some(m) => Value::Int(m),
                            None => {
                                return refusal("4012", "abs overflow".to_string());
                            }
                        },
                        Value::Float(f) => Value::Float(f.abs()),
                        _ => unreachable!(),
                    });
                }
                "round" => {
                    let v = ev_num(&arg_vals[0])?;
                    return Ok(match v {
                        // f64::round rounds half away from zero,
                        // which is Erlang's round/1.
                        Value::Int(n) => Value::Int(n),
                        Value::Float(f) => Value::Int(f.round() as i64),
                        _ => unreachable!(),
                    });
                }
                "trunc" => {
                    let v = ev_num(&arg_vals[0])?;
                    return Ok(match v {
                        Value::Int(n) => Value::Int(n),
                        Value::Float(f) => Value::Int(f.trunc() as i64),
                        _ => unreachable!(),
                    });
                }
                "min" | "max" => {
                    let (a, b) = (ev_num(&arg_vals[0])?, ev_num(&arg_vals[1])?);
                    let less = match (&a, &b) {
                        (Value::Int(x), Value::Int(y)) => x < y,
                        (x, y) => as_f64(x) < as_f64(y),
                    };
                    return Ok(if name == "min" {
                        if less { a } else { b }
                    } else if less {
                        b
                    } else {
                        a
                    });
                }
                // G13 (C1): conversion BIFs (char lists only).
                "atom_to_list" => match &arg_vals[0] {
                    Value::Atom(s) => {
                        return Ok(Value::List(
                            s.bytes().map(|b| Value::Int(b as i64)).collect(),
                        ));
                    }
                    _ => return refusal("4012", "atom_to_list/1 on non-atom".to_string()),
                },
                "integer_to_list" => match &arg_vals[0] {
                    Value::Int(n) => {
                        return Ok(Value::List(
                            n.to_string()
                                .bytes()
                                .map(|b| Value::Int(b as i64))
                                .collect(),
                        ));
                    }
                    _ => {
                        return refusal(
                            "4012",
                            "integer_to_list/1 on non-integer".to_string(),
                        );
                    }
                },
                "list_to_atom" => match &arg_vals[0] {
                    Value::List(items) => {
                        let mut bytes = Vec::new();
                        for x in items {
                            match x {
                                Value::Int(n) if (0..=255).contains(n) => {
                                    bytes.push(*n as u8)
                                }
                                _ => {
                                    return refusal(
                                        "4012",
                                        "list_to_atom/1 on non-char list".to_string(),
                                    );
                                }
                            }
                        }
                        return match String::from_utf8(bytes) {
                            Ok(s) => Ok(atom(&s)),
                            Err(_) => {
                                refusal("4012", "list_to_atom/1 not valid UTF-8".to_string())
                            }
                        };
                    }
                    _ => {
                        return refusal("4012", "list_to_atom/1 on non-list".to_string());
                    }
                },
                // G13 (C3): tuple_size/1.
                "tuple_size" => match &arg_vals[0] {
                    Value::Tuple(items) => return Ok(Value::Int(items.len() as i64)),
                    _ => return refusal("4012", "tuple_size/1 on non-tuple".to_string()),
                },
                // G13 (C3): element/2 is auto-imported, so the
                // unqualified form is valid Erlang too (the
                // erlang:-prefixed form is handled in the remote
                // section below with the same logic).
                "element" => match (&arg_vals[0], &arg_vals[1]) {
                    (Value::Int(n), Value::Tuple(items)) => {
                        if *n < 1 || *n as usize > items.len() {
                            return refusal(
                                "4012",
                                "element/2 index out of range".to_string(),
                            );
                        }
                        return Ok(items[(*n - 1) as usize].clone());
                    }
                    _ => return refusal("4012", "element/2 on non-tuple".to_string()),
                },
                "length" => match &arg_vals[0] {
                    Value::List(v) => return Ok(Value::Int(v.len() as i64)),
                    _ => return refusal("4012", "length/1 on non-list".to_string()),
                },
                "byte_size" => match &arg_vals[0] {
                    Value::Bytes(v) => return Ok(Value::Int(v.len() as i64)),
                    _ => return refusal("4012", "byte_size/1 on non-binary".to_string()),
                },
                "binary_to_list" => match &arg_vals[0] {
                    Value::Bytes(v) => {
                        return Ok(Value::List(
                            v.iter().map(|b| Value::Int(*b as i64)).collect(),
                        ))
                    }
                    _ => {
                        return refusal(
                            "4012",
                            "binary_to_list/1 on non-binary".to_string(),
                        )
                    }
                },
                "self" => return refusal("4012", "self() in constant evaluation".to_string()),
                "spawn" | "spawn_link" => {
                    // G13 (C9): spawn_link like spawn — neither can
                    // run in constant evaluation.
                    return refusal(
                        "4012",
                        format!("{} in constant evaluation", name),
                    );
                }
                _ => {}
            }
            // G13 (C7): a call to a variable holding a fun applies
            // it; a bound non-fun value called as a function is
            // 4007; an unbound name falls through to the module
            // lookup below (4011 when unknown).
            if let Some(v) = env.get(&name) {
                let v = v.clone();
                return match &v {
                    Value::Fun(..) => self.apply_fun(&v, &arg_vals),
                    _ => refusal("4007", "calling a non-fun value".to_string()),
                };
            }
            let key: FnKey = (name.clone(), arg_vals.len());
            let clauses = match self.module.get_func(&key) {
                Some(c) => c.clone(),
                None => {
                    return refusal(
                        "4011",
                        format!("unknown function {}/{}", name, arg_vals.len()),
                    )
                }
            };
            if self.depth > EVAL_MAX_DEPTH {
                return refusal("4012", "recursion too deep in evaluation".to_string());
            }
            // trace: record argument and result types (join failures pass)
            {
                let ent = self.trace_entry(&key, arg_vals.len());
                for (j, a) in arg_vals.iter().enumerate() {
                    if let Ok(t) = type_of_value(a) {
                        let t = trace_ty(t);
                        if let Ok(joined) = join_types(&ent.args[j], &t) {
                            ent.args[j] = joined;
                        } else if matches!(
                            (&ent.args[j], &t),
                            (Ty::F64, Ty::Atom) | (Ty::Atom, Ty::F64)
                        ) {
                            // G24: a float/atom two-form parameter is
                            // a Dual — the join cannot merge them, so
                            // record the dual form instead of silently
                            // keeping the first-seen type.
                            ent.args[j] = Ty::Dual;
                        } else if matches!(
                            (&ent.args[j], &t),
                            (Ty::Dual, Ty::I64) | (Ty::I64, Ty::Dual)
                        ) {
                            // G44: a dual/int three-form parameter is
                            // a Tri — the join cannot merge them, so
                            // record the tri form instead of silently
                            // keeping the first-seen type (mirror of
                            // the G24 arm above; the ret arm is
                            // untouched — Tri is a parameter form only
                            // this gate, and a Tri already covers all
                            // three forms so it sticks once formed).
                            ent.args[j] = Ty::Tri;
                        } else if matches!(
                            (&ent.args[j], &t),
                            (Ty::I64, Ty::Atom) | (Ty::Atom, Ty::I64)
                        ) {
                            // G46: an int/atom two-form parameter is
                            // a Tri — the join cannot merge them, so
                            // record the tri form instead of silently
                            // keeping the first-seen type (mirror of
                            // the G24/G44 arms above).
                            ent.args[j] = Ty::Tri;
                        } else if let Some(u) = union_of(&ent.args[j], &t) {
                            // G53 (D2): a container/other two-form
                            // parameter is a Union — the join cannot
                            // merge them, so record the union form
                            // instead of silently keeping the
                            // first-seen type (mirror of G24/G44/G46).
                            ent.args[j] = u;
                        }
                    }
                }
            }
            for cl in &clauses {
                let mut b: Env = Env::new();
                let mut ok = true;
                for (p, v) in cl.args.iter().zip(arg_vals.iter()) {
                    match ev_match(p, v, &Env::new())? {
                        Some(bb) => b.extend(bb),
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                let mut env2 = b;
                if let Some(guard) = &cl.guard {
                    if !self.ev_guard(guard, &mut env2)? {
                        continue;
                    }
                }
                self.depth += 1;
                let r = self.ev_body(&cl.body, &mut env2);
                self.depth -= 1;
                let r = r?;
                {
                    let ent = self.trace_entry(&key, arg_vals.len());
                    if let Ok(t) = type_of_value(&r) {
                        let t = trace_ty(t);
                        if let Ok(joined) = join_types(&ent.ret, &t) {
                            ent.ret = joined;
                        } else if matches!(
                            (&ent.ret, &t),
                            (Ty::F64, Ty::Atom) | (Ty::Atom, Ty::F64)
                        ) {
                            // G25: a float/atom two-form return is a
                            // Dual — the join cannot merge them, so
                            // record the dual form instead of silently
                            // keeping the first-seen type (mirror of
                            // the G24 arg-join arm above).
                            ent.ret = Ty::Dual;
                        } else if matches!(
                            (&ent.ret, &t),
                            (Ty::I64, Ty::Atom) | (Ty::Atom, Ty::I64)
                        ) {
                            // G46: an int/atom two-form return is a
                            // Tri — the join cannot merge them, so
                            // record the tri form instead of silently
                            // keeping the first-seen type (mirror of
                            // the G25 arm above).
                            ent.ret = Ty::Tri;
                        } else if matches!(
                            (&ent.ret, &t),
                            (Ty::Dual, Ty::I64) | (Ty::I64, Ty::Dual)
                        ) {
                            // G47: a dual/int three-form return is a
                            // Tri — mirror of the G44 arg-join arm.
                            // Without it the trace ret latches Dual
                            // while the lowered value is Tri, and the
                            // return builder refuses 4011 (m_di_ret:
                            // the (F64,Atom) join latches Dual first,
                            // the I64 join then makes the value Tri
                            // but the scheme never re-routes).
                            ent.ret = Ty::Tri;
                        }
                    }
                }
                return Ok(r);
            }
            return refusal("4012", "function_clause in constant evaluation".to_string());
        }
        let module = module.unwrap();
        // lists:* remote calls live in lists.rs (G4 split: eval.rs
        // would otherwise exceed the 700-line cap).
        if let Some(r) = self.ev_lists_call(&module, &name, &arg_vals) {
            return r;
        }
        // G12 (L11a): string:len/1 and string:concat/2, same file.
        if let Some(r) = self.ev_string_call(&module, &name, &arg_vals) {
            return r;
        }
        // G13 (K2): maps:* remote calls (maps.rs).
        if let Some(r) = self.ev_maps_call(&module, &name, &arg_vals) {
            return r;
        }
        // G13 (C3): erlang:element/2 (1-based tuple slot).
        if module == "erlang" && name == "element" && arg_vals.len() == 2 {
            return match (&arg_vals[0], &arg_vals[1]) {
                (Value::Int(n), Value::Tuple(items)) => {
                    if *n < 1 || *n as usize > items.len() {
                        refusal("4012", "element/2 index out of range".to_string())
                    } else {
                        Ok(items[(*n - 1) as usize].clone())
                    }
                }
                _ => refusal("4012", "element/2 on non-tuple".to_string()),
            };
        }
        if module == "io" && name == "format" {
            return Ok(atom("ok"));
        }
        refusal(
            "4010",
            format!("unsupported remote call {}:{}/{}", module, name, arg_vals.len()),
        )
    }
}

/// G53 (D2): the Union form for a pair of traced argument types
/// whose join failed — a container/other pair. Containers, in
/// priority order: list 0, map 1, tagged tuple 2; the other side is a scalar or a
/// lower-kind container, the container side the higher-kind one,
/// so the result does not depend on call order. Same-kind
/// containers and all other pairs return None. A Union has no
/// kind, so it sticks once formed.
fn union_of(a: &Ty, b: &Ty) -> Option<Ty> {
    fn kind(t: &Ty) -> Option<u8> {
        match t {
            Ty::TupleVal(_) => Some(2),
            Ty::Map(..) => Some(1),
            Ty::List(..) => Some(0),
            _ => None,
        }
    }
    let scalar = |t: &Ty| matches!(t, Ty::I64 | Ty::F64 | Ty::Atom);
    match (kind(a), kind(b)) {
        (Some(x), Some(y)) if x != y => {
            let (c, o) = if x > y { (a, b) } else { (b, a) };
            Some(Ty::Union(Box::new(c.clone()), Box::new(o.clone())))
        }
        (Some(_), None) if scalar(b) => {
            Some(Ty::Union(Box::new(a.clone()), Box::new(b.clone())))
        }
        (None, Some(_)) if scalar(a) => {
            Some(Ty::Union(Box::new(b.clone()), Box::new(a.clone())))
        }
        _ => None,
    }
}
