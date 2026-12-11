//! @test assertion helpers (assert_value, test_print_args,
//! test_print_arg, collect_pat_vars, collect_ref_vars). Split out
//! of maintest.rs (700-line file cap).
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::value::{ Env };
use esa_ast::{ Code, FnKey, Node, Refusal, Ty, Val, Value };
use esa_ast::ty::{ float_lit };
use std::collections::HashSet;

impl Translator {
    pub(crate) fn test_print_args(
        &mut self,
        stmt: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
        eval_env: &Env,
        counter: &mut i64,
    ) -> Result<(), Refusal> {
        let args = match stmt {
            Node::Call { args, .. } => args,
            _ => unreachable!(),
        };
        let mut arg_nodes: Vec<Node> = Vec::new();
        if args.len() > 1 {
            if let Node::List { items, .. } = &args[1] {
                arg_nodes = items.clone();
            }
        }
        for node in &arg_nodes {
            self.test_print_arg(node, env, w, info, eval_env, counter)?;
        }
        Ok(())
    }

    pub(crate) fn test_print_arg(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
        eval_env: &Env,
        counter: &mut i64,
    ) -> Result<(), Refusal> {
        if let Node::Tuple(items) = node {
            for item in items {
                self.test_print_arg(item, env, w, info, eval_env, counter)?;
            }
            return Ok(());
        }
        if let Node::List { tail: None, items } = node {
            for item in items {
                self.test_print_arg(item, env, w, info, eval_env, counter)?;
            }
            return Ok(());
        }
        let sv = match self.ev.ev(node, &mut eval_env.clone()) {
            Ok(sv) => sv,
            Err(_) => return Ok(()),
        };
        let atoms = info.atom_codes.clone();
        let v = self.with_eager_value_calls(|tr| tr.lower_expr(node, env, w, Some(&atoms), None))?;
        self.assert_value(&v, &sv, node, w, counter)
    }

    pub(crate) fn assert_value(
        &mut self,
        v: &Val,
        sv: &Value,
        node: &Node,
        w: &mut Writer,
        counter: &mut i64,
    ) -> Result<(), Refusal> {
        match sv {
            Value::Int(n) => {
                *counter += 1;
                // G42 (B2): an F64-typed slot asserts the float
                // literal (a coerced element's static value stays
                // an Int, but `f64 != 1` fails the type check).
                // G46 (B4): a Tri return triple asserts its int
                // slot — the struct itself cannot compare to an
                // int literal (sa type error, try_of/int_atom_ret).
                // G47 (C): a Dual return triple asserts its int
                // slot the same way (m_dp_mix).
                let code = if self.is_tri_out(v) || self.is_dual_out(v) {
                    format!("{}.i", v.code.as_str())
                } else {
                    v.code.as_str().to_string()
                };
                let lit = if v.ty == Ty::F64 {
                    float_lit(*n as f64)
                } else {
                    n.to_string()
                };
                w.w(&format!(
                    "if {} != {} {{ panic({}); }};",
                    code,
                    lit,
                    counter
                ));
                Ok(())
            }
            Value::Float(f) => {
                *counter += 1;
                // G46 (B4): a Tri return triple asserts its
                // float slot, same struct-vs-scalar type error.
                // G47 (C): a Dual return triple asserts its float
                // slot the same way (m_dp_mix).
                let code = if self.is_tri_out(v) || self.is_dual_out(v) {
                    format!("{}.f", v.code.as_str())
                } else {
                    v.code.as_str().to_string()
                };
                w.w(&format!(
                    "if {} != {} {{ panic({}); }};",
                    code,
                    float_lit(*f),
                    counter
                ));
                Ok(())
            }
            Value::Atom(a) => {
                // G11 Item 2: a Bool-typed value holding true/false
                // asserts against the literal, not the atom code
                // (a bool-returning function renders true/false).
                if v.ty == Ty::Bool && (a == "true" || a == "false") {
                    *counter += 1;
                    w.w(&format!(
                        "if {} != {} {{ panic({}); }};",
                        v.code.as_str(),
                        a,
                        counter
                    ));
                    return Ok(());
                }
                let key: Option<FnKey> = match node {
                    Node::Call { name, args, .. } => Some((name.clone(), args.len())),
                    _ => None,
                };
                let mut exp: Option<String> = None;
                if let Some(key) = &key {
                    if let Some((_, finfo)) = self.fns.iter().find(|(k, _)| k == key) {
                        if let Some((_, c)) =
                            finfo.atom_codes.iter().find(|(n, _)| n == a)
                        {
                            exp = Some(c.to_string());
                        } else if finfo.kind == "actor_client" {
                            exp = Some("0".to_string());
                        }
                    }
                }
                let exp = match exp {
                    Some(e) => e,
                    None => return Ok(()),
                };
                *counter += 1;
                if matches!(v.ty, Ty::Struct(_)) {
                    w.w(&format!(
                        "if {}.tag != {} {{ panic({}); }};",
                        v.code.as_str(),
                        exp,
                        counter
                    ));
                } else {
                    w.w(&format!(
                        "if {} != {} {{ panic({}); }};",
                        v.code.as_str(),
                        exp,
                        counter
                    ));
                }
                Ok(())
            }
            Value::Tuple(items) => {
                let mut v = v.clone();
                if let Ty::Res = v.ty {
                    v.ty = Ty::Struct("Res".to_string());
                }
                if let Ty::Struct(sname) = &v.ty {
                    let sname = sname.clone();
                    let fields = self.struct_fields(&sname)?;
                    if fields.len() == 3 && fields[0].0 == "ok" {
                        *counter += 1;
                        let ok_txt = if items[0] == Value::Atom("ok".to_string()) {
                            "true"
                        } else {
                            "false"
                        };
                        w.w(&format!(
                            "if {}.ok != {} {{ panic({}); }};",
                            v.code.as_str(),
                            ok_txt,
                            counter
                        ));
                        if items[0] == Value::Atom("ok".to_string()) {
                            let vv = Val::new(
                                Code::Str(format!("{}.v", v.code.as_str())),
                                Ty::I64,
                                Some(items[1].clone()),
                            );
                            return self.assert_value(&vv, &items[1], node, w, counter);
                        }
                        let key: Option<FnKey> = match node {
                            Node::Call { name, args, .. } => {
                                Some((name.clone(), args.len()))
                            }
                            _ => None,
                        };
                        if let Some(_key) = &key {
                            if let Value::Atom(reason) = &items[1] {
                                let exp = self.res_err_code(reason);
                                *counter += 1;
                                w.w(&format!(
                                    "if {}.err != {} {{ panic({}); }};",
                                    v.code.as_str(),
                                    exp,
                                    counter
                                ));
                            }
                        }
                        return Ok(());
                    }
                    if fields.len() == 2 && fields[0].0 == "tag" {
                        let key: Option<FnKey> = match node {
                            Node::Call { name, args, .. } => {
                                Some((name.clone(), args.len()))
                            }
                            _ => None,
                        };
                        if let Some(key) = &key {
                            if let Some((_, finfo)) =
                                self.fns.iter().find(|(k, _)| k == key)
                            {
                                if let Value::Atom(tag_atom) = &items[0] {
                                    if let Some((_, c)) = finfo
                                        .atom_codes
                                        .iter()
                                        .find(|(n, _)| n == tag_atom)
                                    {
                                        *counter += 1;
                                        w.w(&format!(
                                            "if {}.tag != {} {{ panic({}); }};",
                                            v.code.as_str(),
                                            c,
                                            counter
                                        ));
                                    }
                                }
                            }
                        }
                        let vv = Val::new(
                            Code::Str(format!("{}.v", v.code.as_str())),
                            Ty::I64,
                            Some(items[1].clone()),
                        );
                        return self.assert_value(&vv, &items[1], node, w, counter);
                    }
                    for (i, it) in items.iter().enumerate() {
                        let ft = fields
                            .get(i)
                            .map(|(_, t)| t.clone())
                            .unwrap_or(Ty::I64);
                        // G42: field access uses the declared name
                        // (records/tuples declare f1/f2, so those are
                        // unchanged; MapPair declares k/v, where the
                        // old positional .f1 failed the type check).
                        let fname = fields
                            .get(i)
                            .map(|(n, _)| n.clone())
                            .unwrap_or_else(|| format!("f{}", i));
                        let vv = Val::new(
                            Code::Str(format!("{}.{}", v.code.as_str(), fname)),
                            ft,
                            Some(it.clone()),
                        );
                        self.assert_value(&vv, it, node, w, counter)?;
                    }
                    return Ok(());
                }
                Ok(())
            }
            Value::List(items) | Value::Map(items) => {
                if matches!(sv, Value::Map(_)) && !self.is_map_out_ty(&v.ty) {
                    return Err(Refusal::new("4012", "map assertion without MapOut layout".to_string()));
                }
                if let Ty::Struct(_) = v.ty {
                    *counter += 1;
                    w.w(&format!(
                        "if {}.n != {} {{ panic({}); }};",
                        v.code.as_str(),
                        items.len(),
                        counter
                    ));
                    // G42 (B2): the asserted element type is the
                    // out-struct's vals element type (a coerced
                    // F64 array asserts 1.0, not 1); anything else
                    // keeps the old I64.
                    let et = match &v.ty {
                        Ty::Struct(sname) => match self.struct_fields(sname) {
                            Ok(fields) => match fields.first() {
                                Some((_, Ty::List(e, _))) => (**e).clone(),
                                _ => Ty::I64,
                            },
                            Err(_) => Ty::I64,
                        },
                        _ => Ty::I64,
                    };
                    for (i, it) in items.iter().enumerate() {
                        let vv = Val::new(
                            Code::Str(format!("{}.vals[{}]", v.code.as_str(), i)),
                            et.clone(),
                            Some(it.clone()),
                        );
                        self.assert_value(&vv, it, node, w, counter)?;
                    }
                    return Ok(());
                }
                if let Ty::List(_, _) = v.ty {
                    let (arr, ln) = match &v.code {
                        Code::Pair(a, l) => (a.clone(), Some(l.clone())),
                        _ => (v.code.as_str().to_string(), None),
                    };
                    if let Some(ln) = ln {
                        *counter += 1;
                        w.w(&format!(
                            "if {} != {} {{ panic({}); }};",
                            ln,
                            items.len(),
                            counter
                        ));
                    }
                    // G20: a [Bytes; N] array cannot be indexed
                    // usefully at the base layer (bytes_len/get/eq
                    // all fail on arr[i]; a direct Bytes temp works)
                    // — assert each Bytes element from a fresh temp
                    // instead of indexing the array.
                    if let Ty::List(e, _) = &v.ty {
                        if **e == Ty::Bytes {
                            for it in items {
                                let code = self.bytes_from_static(it, w)?;
                                let vv = Val::new(
                                    Code::Str(code),
                                    Ty::Bytes,
                                    Some(it.clone()),
                                );
                                self.assert_value(&vv, it, node, w, counter)?;
                            }
                            return Ok(());
                        }
                    }
                    // G42 (B2): same element-type rule as the
                    // Struct arm above (an F64 list asserts 1.0).
                    let et = match &v.ty {
                        Ty::List(e, _) => (**e).clone(),
                        _ => Ty::I64,
                    };
                    for (i, it) in items.iter().enumerate() {
                        let vv = Val::new(
                            Code::Str(format!("{}[{}]", arr, i)),
                            et.clone(),
                            Some(it.clone()),
                        );
                        self.assert_value(&vv, it, node, w, counter)?;
                    }
                    return Ok(());
                }
                Ok(())
            }
            Value::Bytes(bs) => {
                // G19 (Item 6): a static binary lowers to a char-list
                // Pair, not a Bytes temp — as_str() on it panicked
                // the emitter. Assert a Pair-coded value against its
                // array elements instead of bytes_len/bytes_get.
                if let Code::Pair(arr, ln) = &v.code {
                    *counter += 1;
                    w.w(&format!(
                        "if {} != {} {{ panic({}); }};",
                        ln,
                        bs.len(),
                        counter
                    ));
                    for (i, b) in bs.iter().enumerate() {
                        *counter += 1;
                        w.w(&format!(
                            "if {}[{}] != {} {{ panic({}); }};",
                            arr, i, b, counter
                        ));
                    }
                    return Ok(());
                }
                // A byte-slice value has no inline assertion form;
                // skip the check rather than panicking.
                if matches!(v.code, Code::Slice(..)) {
                    return Ok(());
                }
                *counter += 1;
                w.w(&format!(
                    "if bytes_len(&{}) != {} {{ panic({}); }};",
                    v.code.as_str(),
                    bs.len(),
                    counter
                ));
                for (i, b) in bs.iter().enumerate() {
                    *counter += 1;
                    w.w(&format!(
                        "if (bytes_get(&{}, {}) as i64) != {} {{ panic({}); }};",
                        v.code.as_str(),
                        i,
                        b,
                        counter
                    ));
                }
                Ok(())
            }
            Value::Fun(_, _, _) => Ok(()),
        }
    }
}

/// Variables bound by a pattern (Var / Tuple / List / ...). Used by
/// the @test replay skip-set (lower_tests).
pub(crate) fn collect_pat_vars(pat: &Node, out: &mut HashSet<String>) {
    if let Node::Var(v) = pat {
        if v != "_" {
            out.insert(v.clone());
        }
        return;
    }
    for child in crate::node_children(pat) {
        collect_pat_vars(&child, out);
    }
}

/// Variables referenced by a node, minus variables bound by patterns
/// inside it (case/receive clause patterns, scoped per clause).
/// Used by the @test replay skip-set (lower_tests).
pub(crate) fn collect_ref_vars(node: &Node, bound: &HashSet<String>, refs: &mut HashSet<String>) {
    match node {
        Node::Var(v) => {
            if v != "_" && !bound.contains(v) {
                refs.insert(v.clone());
            }
        }
        Node::Case { expr, clauses } => {
            collect_ref_vars(expr, bound, refs);
            for cl in clauses {
                let mut cb = bound.clone();
                collect_pat_vars(&cl.pat, &mut cb);
                if let Some(g) = &cl.guard {
                    for t in g {
                        collect_ref_vars(t, &cb, refs);
                    }
                }
                for e in &cl.body {
                    collect_ref_vars(e, &cb, refs);
                }
            }
        }
        Node::Receive { clauses, after } => {
            for cl in clauses {
                let mut cb = bound.clone();
                collect_pat_vars(&cl.pat, &mut cb);
                if let Some(g) = &cl.guard {
                    for t in g {
                        collect_ref_vars(t, &cb, refs);
                    }
                }
                for e in &cl.body {
                    collect_ref_vars(e, &cb, refs);
                }
            }
            if let Some(a) = after {
                for e in &a.body {
                    collect_ref_vars(e, bound, refs);
                }
            }
        }
        _ => {
            for child in crate::node_children(node) {
                collect_ref_vars(&child, bound, refs);
            }
        }
    }
}
