//! Local-call lowering and SLA literal/struct helpers
//! (mirrors Python _lower_local_call/_build_struct/
//! _default_value/_sla_literal/_zero_expr).
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::value::{ Env };
use esa_ast::{ Code, Node, Refusal, Ty, Val, Value };

impl Translator {
    pub(crate) fn lower_local_call(
        &mut self,
        info: &esa_ast::FnInfo,
        args: &[(usize, Node)],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let name = info.key.0.clone();
        let mut sla_args: Vec<String> = Vec::new();
        for (j, a) in args {
            let j = *j;
            if info.kind == "struct" {
                if matches!(a, Node::Tuple(_)) {
                    let want = Ty::Struct(info.in_struct.clone().unwrap());
                    let v = self.lower_expr(a, env, w, atoms, Some(&want))?;
                    sla_args.push(v.code.as_str().to_string());
                } else {
                    let v = self.lower_expr(a, env, w, atoms, None)?;
                    if matches!(v.ty, Ty::Struct(_)) {
                        sla_args.push(v.code.as_str().to_string());
                    } else if v.ty == Ty::Res {
                        // G9 (L6): Res -> TagIn projection (muse
                        // #26374 ruling A). A Res value ({ok, V} /
                        // {error, Atom} result shape) is not the
                        // callee's input struct, so project it at
                        // the boundary instead of falling through to
                        // the other_tag fallback below.
                        let proj = self.project_res_to_tag_in(info, &v, w)?;
                        sla_args.push(proj);
                    } else {
                        // G10 (L7): before encoding a non-struct
                        // value as other_tag + zeroed fields, check
                        // whether any clause of the callee could
                        // spuriously match the zeroed fields (a
                        // clause whose conditions do not mention the
                        // tag and hold on zeros). If so, refuse 4011
                        // instead of silently mistranslating. The
                        // catch-all path (G4 match_depth classify(42))
                        // is untouched: it only applies when no clause
                        // is fallback-unsafe.
                        self.check_fallback_safe(info)?;
                        // Non-literal, non-struct argument (e.g. a
                        // scalar like 42, or a variable): encode as the
                        // "other" tag with zeroed fields. The other tag
                        // (tag_atoms.len() + 1) never equals a real
                        // clause tag, so dispatch can only reach a
                        // catch-all clause or the trailing panic — this
                        // is how match_depth's classify(42) reaches its
                        // catch-all. (G10 closed the G4 known
                        // limit above: a clause whose conditions do not
                        // mention the tag can no longer silently match
                        // the zeroed fields — check_fallback_safe
                        // refuses 4011 first. A [] clause shape is
                        // refused even earlier, at layout, by a type
                        // conflict.)
                        let flist = self.struct_fields(info.in_struct.as_ref().unwrap())?;
                        let mut inits = vec![format!("tag: {}", info.other_tag)];
                        for (fname, ftype) in flist.iter().skip(1) {
                            inits.push(format!(
                                "{}: {}",
                                fname,
                                self.zero_expr(ftype)
                            ));
                        }
                        sla_args.push(format!(
                            "{} {{ {} }}",
                            info.in_struct.as_ref().unwrap(),
                            inits.join(", ")
                        ));
                    }
                }
                continue;
            }
            // G25: a Tri parameter travels as a triple with flag
            // istr_ ("is int"); a BL parameter as four slots.
            // Tri is checked before dual_kind (dual_kind answers
            // "A" for an is_number-only param and None for a
            // three-form one); BL is skipped for Tri params (Tri
            // wins on a both-marked param — same order as
            // scalar_clause_env and sla_params).
            if info.is_tri(j) {
                self.push_dual_triple("T", a, env, w, atoms, info, &mut sla_args)?;
                continue;
            }
            if info.is_bl(j) {
                self.push_bl_slots(j, a, env, w, atoms, info, &mut sla_args)?;
                continue;
            }
            // G9 (L8) + G24: a dual parameter travels as a triple
            // (flag, int slot, float slot). A pure-trace Dual param
            // (no guard marks) is a kind-B triple too.
            if let Some(kind) = info.dual_kind(j).or_else(|| {
                if info.param_types.get(j) == Some(&Ty::Dual) {
                    Some("B")
                } else {
                    None
                }
            }) {
                self.push_dual_triple(kind, a, env, w, atoms, info, &mut sla_args)?;
                continue;
            }
            // G53 (D2): a union parameter travels as (flag,
            // container payload, scalar i64, scalar f64).
            if matches!(info.param_types.get(j), Some(Ty::Union(..))) {
                let union_ty = info.param_types.get(j).cloned().unwrap();
                self.push_union_slots(a, env, w, atoms, info, &union_ty, &mut sla_args)?;
                continue;
            }
            if info.kind == "listrec" {
                let v = self.lower_expr(a, env, w, atoms, None)?;
                if !matches!(v.ty, Ty::List(_, _)) {
                    return Err(Refusal::new(
                        "4011",
                        "listrec arg is not a list".to_string(),
                    ));
                }
                let arr_code = match &v.code {
                    Code::Pair(arr, _) => arr.clone(),
                    _ => v.code.as_str().to_string(),
                };
                let out_name = info.out_struct.clone().unwrap();
                let out_fields = self.struct_fields(&out_name)?;
                let (vet, m) = match &out_fields[0].1 {
                    Ty::List(e, m) => ((**e).clone(), *m),
                    _ => unreachable!(),
                };
                // G34: a nested-list out-struct also needs its lens
                // fields (zeroed: the accumulator starts empty).
                // muse 48588: zero_array renders the repeat form
                // (and the correct nested zero, where zero_lit
                // gave a bare "0" per element).
                let mut inits = format!(
                    "vals: {}, n: 0",
                    crate::nest_pair::zero_array(&Ty::List(
                        Box::new(vet.clone()),
                        m
                    ))
                );
                for (fname, ftype) in out_fields.iter().skip(2) {
                    if fname.starts_with("lens") {
                        inits.push_str(&format!(
                            ", {}: {}",
                            fname,
                            crate::nest_pair::zero_array(ftype)
                        ));
                    }
                }
                let code = format!(
                    "{}_rec({}, 0, {} {{ {} }})",
                    name, arr_code, out_name, inits
                );
                let call_node = Node::Call {
                    module: None,
                    name: name.clone(),
                    args: args.iter().map(|(_, a)| a.clone()).collect(),
                };
                let static_v = self.ev.ev(&call_node, &mut Env::new()).ok();
                return Ok(Val::new(
                    Code::Str(code),
                    Ty::Struct(out_name),
                    static_v,
                ));
            }
            if info.kind == "actor_server" || info.kind == "actor_client" {
                if let Node::Var(v) = a {
                    if self.spawn_map.iter().any(|(n, _)| n == v) {
                        continue;
                    }
                    if v.starts_with('_') {
                        continue;
                    }
                }
                let v = self.lower_expr(a, env, w, atoms, None)?;
                sla_args.push(v.code.as_str().to_string());
                continue;
            }
            let want_t: Option<Ty> = info.param_types.get(j).cloned();
            if let Some(Ty::List(_, _)) = want_t {
                let want = want_t.clone().unwrap();
                let v = self.lower_expr(a, env, w, atoms, Some(&want))?;
                if !matches!(v.ty, Ty::List(_, _)) {
                    return Err(Refusal::new(
                        "4011",
                        "list param got non-list".to_string(),
                    ));
                }
                let (arr, ln) = match &v.code {
                    Code::Pair(a, l) => (a.clone(), l.clone()),
                    _ => unreachable!(),
                };
                // D2 (G8): build-exe requires the array argument to
                // be exactly the traced size. Literals are padded in
                // lower_list; a shorter variable cannot be padded, so
                // refuse loudly instead of emitting a .sla that fails
                // type-checking.
                let want_n = match &want {
                    Ty::List(_, n) => *n,
                    _ => unreachable!(),
                };
                let got_n = match &v.ty {
                    Ty::List(_, n) => *n,
                    _ => unreachable!(),
                };
                if got_n < want_n && !arr.starts_with('[') {
                    return Err(Refusal::new(
                        "4012",
                        "list argument shorter than the traced parameter size".to_string(),
                    ));
                }
                sla_args.push(arr);
                sla_args.push(ln);
                // G34: a nested-list parameter additionally takes
                // its inner lengths (one `<nm>_lens` array per inner
                // level); a missing threaded shape refuses loudly.
                if crate::nest_pair::is_nested_list(&want) {
                    self.push_lens_args(&want, &v, &mut sla_args, w)?;
                }
                continue;
            }
            // G39: a hetero-list parameter travels as a single array
            // argument (callee declares `[i64; N]`); see push_hetero_arg.
            if matches!(&want_t, Some(Ty::HeteroList(_))) {
                self.push_hetero_arg(a, env, w, atoms, want_t.as_ref().unwrap(), &mut sla_args)?;
                continue;
            }
            // D1 (G8): a tagged-tuple parameter travels as (tag,
            // payload). The tag is the callee's input-atom code for
            // the leading atom (the same table the callee's case
            // compares against); the payload is lowered as an
            // expression and coerced to the traced payload type. A
            // value that already is a (tag, payload) pair (passed
            // through from another tuple parameter) is forwarded as
            // is. Anything else is refused loudly.
            if let Some(Ty::TupleVal(ts)) = want_t.clone() {
                if ts.len() != 2 || ts[0] != Ty::Atom {
                    return Err(Refusal::new(
                        "4012",
                        "tuple parameter without a leading tag atom is not supported"
                            .to_string(),
                    ));
                }
                let pt = ts[1].clone();
                if !matches!(a, Node::Tuple(_)) {
                    let v = self.lower_expr(a, env, w, atoms, None)?;
                    if let Ty::TupleVal(_) = v.ty {
                        if let Code::Pair(t, p) = &v.code {
                            sla_args.push(t.clone());
                            sla_args.push(p.clone());
                            continue;
                        }
                    }
                    return Err(Refusal::new(
                        "4012",
                        "tuple parameter got a non-tuple value".to_string(),
                    ));
                }
                let items = match a {
                    Node::Tuple(items) => items,
                    _ => unreachable!(),
                };
                // G53 (D2): the literal (tag, payload) push is shared
                // with the union tuple container (see union.rs).
                self.push_tuple_literal(items, info, env, w, atoms, &pt, &mut sla_args)?;
                continue;
            }
            // G18 (K1): a map parameter travels as its MapOut
            // out-struct; widen the argument when the capacities differ.
            if let Some(Ty::Struct(want_name)) = want_t.clone() {
                if self.is_map_out_ty(&Ty::Struct(want_name.clone())) {
                    let v = self.lower_expr(a, env, w, atoms, None)?;
                    let code = self.widen_map_arg(&v, &want_name, w)?;
                    sla_args.push(code);
                    continue;
                }
            }
            if want_t == Some(Ty::Atom) {
                if let Node::Atom(a_name) = a {
                    let code = self.caller_atom_code(info, a_name, atoms);
                    sla_args.push(code.to_string());
                } else {
                    let v = self.lower_expr(a, env, w, atoms, None)?;
                    if let Some(Value::Atom(sa)) = &v.statik {
                        let code = self.caller_atom_code(info, sa, atoms);
                        sla_args.push(code.to_string());
                    } else if v.ty == Ty::Atom {
                        sla_args.push(v.code.as_str().to_string());
                    } else {
                        return Err(Refusal::new(
                            "4011",
                            "atom param got non-atom".to_string(),
                        ));
                    }
                }
                continue;
            }
            let v = self.lower_expr(a, env, w, atoms, None)?;
            if want_t == Some(Ty::Bytes) {
                if let Ty::List(_, n) = v.ty {
                    let arr = match &v.code {
                        Code::Pair(a, _) => a.clone(),
                        _ => v.code.as_str().to_string(),
                    };
                    let mut cur = self.tmp();
                    w.w(&format!("let {} = bytes_new();", cur));
                    for i in 0..n {
                        let nb = self.tmp();
                        w.w(&format!(
                            "let {} = bytes_push(&{}, ({}[{}] as u8));",
                            nb, cur, arr, i
                        ));
                        cur = nb;
                    }
                    sla_args.push(cur);
                    continue;
                }
            }
            let mut v = v;
            if let Some(wt) = &want_t {
                v = self.coerce(&v, wt)?;
            }
            let s = match &v.code {
                Code::Str(s) => s.clone(),
                _ => return Err(Refusal::new("4012", "call argument is not a scalar value".to_string())),
            };
            sla_args.push(s);
        }
        let call_node = Node::Call {
            module: None,
            name: name.clone(),
            args: args.iter().map(|(_, a)| a.clone()).collect(),
        };
        let static_v = self.ev.ev(&call_node, &mut Env::new()).ok();
        let ret = info.ret_type.clone();
        // G7 item B: a call to an mb-client passes the caller's
        // mailbox as an extra trailing argument (mb_caller_var is
        // "mb_main" in main/0, "mb_caller" in an mb-client body).
        // collect_mb refuses the call when there is no mailbox to
        // pass, so mb_caller_var is Some here whenever the callee is
        // an mb-client; None is a loud refusal, never a silent
        // default.
        //
        // The client returns MbRet { v, mb } (the received value plus
        // the updated mailbox). SimMailbox is passed by value, so the
        // removal inside the client must be carried back: spill the
        // call into a temp, write its .mb back into the caller's
        // mailbox variable, and yield its .v as the call value.
        // (Emitting the let + write-back here follows the Bytes
        // pattern above: lower_expr may emit statements into w while
        // building an argument, and the statements land before the
        // enclosing expression uses the value.)
        if self.mb_clients.contains(&info.key) {
            let mbvar = match &self.mb_caller_var {
                Some(mbvar) => mbvar.clone(),
                None => {
                    return Err(Refusal::new(
                        "3002",
                        "call to mailbox client from a function without a mailbox"
                            .to_string(),
                    ));
                }
            };
            sla_args.push(mbvar.clone());
            let code = format!("{}({})", name, sla_args.join(", "));
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, code));
            w.w(&format!("{} = {}.mb;", mbvar, tmp));
            return Ok(Val::new(
                Code::Str(format!("{}.v", tmp)),
                ret.unwrap_or(Ty::Unknown),
                static_v,
            ));
        }
        // G11 Item 5: a call to a list-returning scalar function
        // yields the out-struct {vals, n}; spill it into a temp and
        // hand out the (vals, n) pair, so every consumer sees an
        // ordinary list value (call args, length/1, lists:sum, bind,
        // case-on-list). This follows the mb-client precedent above:
        // lower_expr may emit statements into w while building a
        // value, and they land before the enclosing expression uses
        // it.
        if info.out_scheme.as_deref() == Some("list") {
            let code = format!("{}({})", name, sla_args.join(", "));
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, code));
            let out_name = info.out_struct.clone().ok_or_else(|| {
                Refusal::new("4012", "list return without out struct".to_string())
            })?;
            let fields = self.struct_fields(&out_name)?;
            let (vet, n) = match &fields[0].1 {
                Ty::List(e, n) => ((**e).clone(), *n),
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "list return struct has no list vals field".to_string(),
                    ))
                }
            };
            // G38 (B1): computed before `vet` moves into the
            // return type below (see the shape gate).
            let nested_ret = crate::nest_pair::is_listish(&vet);
            let mut v = Val::new(
                Code::Pair(format!("{}.vals", tmp), format!("{}.n", tmp)),
                Ty::List(Box::new(vet), n),
                static_v,
            );
            // G34: a nested-list return carries its inner lengths
            // in the out-struct `lens` fields (see nest_pair).
            // G38 (B1): a hetero return has no lens field (its
            // inner length is fixed in the type, not a lens), so
            // the shape must be attached on the element type,
            // not on the presence of a lens field -- otherwise
            // l.shape is None and lower_list_nest refuses the
            // runtime arm (mk(a,1)==mk(a,1) was 4012).
            if nested_ret {
                let rt = v.ty.clone();
                v = v.with_shape(crate::nest_pair::out_shape(&tmp, &rt));
            }
            // G42 (A2): a hetero-list return rebuilds its type
            // from the registry (the out-struct's vals field is a
            // flat [i64; N], which would otherwise type the value
            // as a uniform List(I64) and compare its atom-code
            // positions numerically).
            if let Some(tys) = self
                .hetero_out_structs
                .iter()
                .find(|(n, _)| n == &out_name)
                .map(|(_, t)| t.clone())
            {
                v = Val::new(v.code.clone(), Ty::HeteroList(tys), v.statik.clone());
            }
            return Ok(v);
        }
        // G18 (K1): a call to a map-returning scalar function yields
        // the MapOut out-struct; spill it into a temp and hand out
        // the struct value (like the "list" branch above, but no
        // Pair split — the MapOut itself is the value).
        if info.out_scheme.as_deref() == Some("map") {
            let code = format!("{}({})", name, sla_args.join(", "));
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, code));
            let out_name = info.out_struct.clone().ok_or_else(|| {
                Refusal::new("4012", "map return without out struct".to_string())
            })?;
            return Ok(Val::new(
                Code::Str(tmp),
                Ty::Struct(out_name),
                static_v,
            ));
        }
        // G25: a call to a Dual-returning scalar function yields
        // the out-struct triple {is_float, i, f}; spill it into a
        // temp and hand out the struct value. The comparison
        // recognises the struct name (see dual_out_structs) and
        // reads the triple's fields; any other consumer sees an
        // ordinary struct and refuses loudly (arithmetic via coerce
        // 4011, print 4013).
        if info.out_scheme.as_deref() == Some("dual") {
            let code = format!("{}({})", name, sla_args.join(", "));
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, code));
            let out_name = info.out_struct.clone().ok_or_else(|| {
                Refusal::new("4012", "dual return without out struct".to_string())
            })?;
            return Ok(Val::new(
                Code::Str(tmp),
                Ty::Struct(out_name),
                static_v,
            ));
        }
        // G46: a call to a Tri-returning scalar function yields
        // the out-struct triple {is_int, i, f}; spill it into a
        // temp and hand out the struct value (mirror of the
        // "dual" branch above). The comparison recognises the
        // struct name (see tri_out_structs) and reads the
        // triple's fields; any other consumer sees an ordinary
        // struct and refuses loudly (arithmetic via coerce 4011,
        // print 4013).
        if info.out_scheme.as_deref() == Some("tri") {
            let code = format!("{}({})", name, sla_args.join(", "));
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, code));
            let out_name = info.out_struct.clone().ok_or_else(|| {
                Refusal::new("4012", "tri return without out struct".to_string())
            })?;
            return Ok(Val::new(
                Code::Str(tmp),
                Ty::Struct(out_name),
                static_v,
            ));
        }
        let mut code = format!("{}({})", name, sla_args.join(", "));
        if self.eager_value_calls && matches!(info.kind.as_str(), "scalar" | "struct")
            && matches!(&ret, Some(Ty::I64 | Ty::F64 | Ty::Bool | Ty::Atom | Ty::Struct(_) | Ty::Res))
        {
            // Arguments are being lowered in source order. Complete the
            // call here, before later argument preludes and before an
            // outer println can begin streaming its format chunks.
            // A result projected into multiple fields is also evaluated once.
            code = self.materialize(&code, w);
        }
        Ok(Val::new(Code::Str(code), ret.unwrap_or(Ty::Unknown), static_v))
    }

    /// G9 (L6): project a Res value onto a tagged-tuple input
    /// struct (TagIn). Emits `let tN = <res expr>;` plus a tag
    /// temp into `w`, and returns the struct literal. The tag is
    /// the callee's input-atom code for "ok" when res.ok, else
    /// its code for "error" (an atom missing from the callee's
    /// table yields its other_atom_code, which no clause
    /// matches — the correct semantics for a branch the callee
    /// does not have). The remaining target fields map by name
    /// onto Res's fields (v <- v, err <- err); a target field
    /// with no same-named Res field, or a type mismatch, is a
    /// loud 4011, never a silent zero. This is a new conversion
    /// at the Res -> TagIn boundary (muse #26374 ruling A); it
    /// does not touch the catch-all other_tag fallback in
    /// lower_local_call, which G4 match_depth's classify(42)
    /// relies on.
    pub(crate) fn project_res_to_tag_in(
        &mut self,
        info: &esa_ast::FnInfo,
        v: &Val,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        let struct_name = info.in_struct.clone().ok_or_else(|| {
            Refusal::new(
                "4011",
                "Res projection without target struct".to_string(),
            )
        })?;
        let target_fields = self.struct_fields(&struct_name)?;
        let (tag_name, tag_ty) = target_fields.first().ok_or_else(|| {
            Refusal::new(
                "4011",
                format!("Res projection target {} has no fields", struct_name),
            )
        })?;
        if tag_name != "tag" || *tag_ty != Ty::I64 {
            return Err(Refusal::new(
                "4011",
                format!(
                    "Res projection target {} does not start with an i64 tag field",
                    struct_name
                ),
            ));
        }
        let res_fields = self.struct_fields("Res")?;
        let code = match &v.code {
            Code::Str(s) => s.clone(),
            _ => {
                return Err(Refusal::new(
                    "4011",
                    "Res projection needs a scalar Res expression".to_string(),
                ))
            }
        };
        let tmp = self.tmp();
        w.w(&format!("let {} = {};", tmp, code));
        let ok_code = self.input_atom_code(info, "ok");
        let err_code = self.input_atom_code(info, "error");
        let tag_tmp = self.tmp();
        w.w(&format!("let {} = {};", tag_tmp, err_code));
        w.w(&format!("if {}.ok {{ {} = {}; }};", tmp, tag_tmp, ok_code));
        let mut inits = vec![format!("tag: {}", tag_tmp)];
        for (fname, ftype) in target_fields.iter().skip(1) {
            let (_rname, rtype) = res_fields.iter().find(|(n, _)| n == fname).ok_or_else(|| {
                Refusal::new(
                    "4011",
                    format!(
                        "Res projection has no field {} for {}",
                        fname, struct_name
                    ),
                )
            })?;
            if rtype != ftype {
                return Err(Refusal::new(
                    "4011",
                    format!("Res projection field {} type mismatch", fname),
                ));
            }
            inits.push(format!("{}: {}.{}", fname, tmp, fname));
        }
        Ok(format!("{} {{ {} }}", struct_name, inits.join(", ")))
    }

    pub(crate) fn build_struct(
        &mut self,
        node: &Node,
        _env: &mut VEnv,
        _w: &mut Writer,
        struct_name: &str,
    ) -> Result<Val, Refusal> {
        let fields = self.struct_fields(struct_name)?;
        let val = self
            .ev
            .ev(node, &mut Env::new())
            .map_err(|_| {
                Refusal::new("4012", "tuple literal not statically known".to_string())
            })?;
        let mut info: Option<esa_ast::FnInfo> = None;
        for (_, fi) in &self.fns {
            if fi.in_struct.as_deref() == Some(struct_name) {
                info = Some(fi.clone());
                break;
            }
        }
        if let Some(info) = info {
            let tag_code = match &val {
                Value::Tuple(items) => {
                    if !items.is_empty() {
                        if let Value::Atom(a) = &items[0] {
                            if let Some(idx) =
                                info.tag_atoms.iter().position(|x| x == a)
                            {
                                idx as i64 + 1
                            } else {
                                info.other_tag
                            }
                        } else {
                            info.other_tag
                        }
                    } else {
                        info.other_tag
                    }
                }
                _ => info.other_tag,
            };
            let mut inits = vec![format!("tag: {}", tag_code)];
            for f in &info.in_fields {
                let fv = match self.value_at_path(&val, &f.path) {
                    Ok(fv) => fv,
                    Err(_) => self.default_value(f.ty.as_ref().unwrap()),
                };
                let lit = self.sla_literal(&fv, f.ty.as_ref().unwrap())?;
                inits.push(format!("{}: {}", f.name, lit));
            }
            return Ok(Val::new(
                Code::Str(format!("{} {{ {} }}", struct_name, inits.join(", "))),
                Ty::Struct(struct_name.to_string()),
                Some(val),
            ));
        }
        if let Value::Tuple(items) = &val {
            let mut inits = Vec::new();
            for (i, (fname, ftype)) in fields.iter().enumerate() {
                let fv = items.get(i).cloned().unwrap_or(Value::Int(0));
                inits.push(format!("{}: {}", fname, self.sla_literal(&fv, ftype)?));
            }
            return Ok(Val::new(
                Code::Str(format!("{} {{ {} }}", struct_name, inits.join(", "))),
                Ty::Struct(struct_name.to_string()),
                Some(val),
            ));
        }
        Err(Refusal::new(
            "4012",
            format!("cannot build struct {}", struct_name),
        ))
    }

}
