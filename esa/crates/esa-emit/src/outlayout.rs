//! Output layout derivation — split out of layout.rs (700-line file cap).
use crate::layout::Shape;
use crate::Translator;
use esa_ast::{FnKey, Node, Refusal, Ty};

impl Translator {
    // ---------- output layout ----------
    pub fn derive_output_layout(&mut self, key: &FnKey) -> Result<(), Refusal> {
        let shapes = self.collect_result_shapes(key);
        if shapes.is_empty() {
            self.fn_info_mut(key).ret_type = None;
            return Ok(());
        }
        let mut kinds: Vec<&str> = {
            let mut k: Vec<&str> = shapes.iter().map(|s| s.kind()).collect();
            k.sort();
            k.dedup();
            k
        };
        // G11 Item 2: a self-recursive call returning an atom counts
        // as an atom shape (e.g. member/2's `false -> member(X, T)`
        // branch), so a boolean-returning recursive function is not
        // "mixed". Sound because a self-call returns exactly the
        // function's own values — the Atom shapes listed here. Calls
        // to other functions are NOT resolved (their atoms are
        // unknown here); those stay "mixed" and refuse loudly.
        if kinds == ["atom", "scalar"] {
            let all_self_atom = shapes.iter().all(|s| match s {
                Shape::Atom(_) => true,
                Shape::Scalar(n) => match n {
                    Node::Call {
                        module,
                        name,
                        args,
                    } if module.is_none() => {
                        *name == key.0 && args.len() == key.1
                    }
                    _ => false,
                },
                _ => false,
            });
            if all_self_atom {
                kinds = vec!["atom"];
            }
        }
        if kinds == ["atom"] {
            let mut atoms: Vec<String> = Vec::new();
            for s in &shapes {
                if let Shape::Atom(a) = s {
                    if !atoms.contains(a) {
                        atoms.push(a.clone());
                    }
                }
            }
            // G11 Item 2: a function returning only true/false is a
            // boolean function (ret Bool), so callers can use it in
            // case patterns and guards as a bool; any other atom
            // stays Atom (rendered as its code).
            let is_bool =
                !atoms.is_empty() && atoms.iter().all(|a| a == "true" || a == "false");
            let info = self.fn_info_mut(key);
            info.out_scheme = Some("atom".to_string());
            info.ret_type = Some(if is_bool { Ty::Bool } else { Ty::Atom });
            for a in atoms {
                if !info.atom_codes.iter().any(|(n, _)| n == &a) {
                    let c = info.atom_codes.len() as i64 + 1;
                    info.atom_codes.push((a, c));
                }
            }
            return Ok(());
        }
        // G14 (C3): a function whose every result is the same
        // record construction returns the record struct directly
        // (no tagged/plain out-struct — those would coerce the
        // fields, e.g. a string field to I64, or drop fields). The
        // Rec struct itself is registered when the body is lowered;
        // the return machinery treats "record" like a scalar (the
        // body value already is the struct — see ret_want /
        // lower_return_value).
        if !shapes.is_empty()
            && shapes.iter().all(|s| matches!(s, Shape::TupleAtom(_, _)))
        {
            let mut rec_name: Option<String> = None;
            let mut is_record = true;
            for s in &shapes {
                if let Shape::TupleAtom(a, rest) = s {
                    match self.module.get_record(a) {
                        Some(def) if rest.len() == def.fields.len() => {
                            match &rec_name {
                                None => rec_name = Some(a.clone()),
                                Some(n) if n == a => {}
                                Some(_) => {
                                    is_record = false;
                                    break;
                                }
                            }
                        }
                        _ => {
                            is_record = false;
                            break;
                        }
                    }
                }
            }
            if is_record {
                if let Some(name) = rec_name {
                    let info = self.fn_info_mut(key);
                    info.out_scheme = Some("record".to_string());
                    info.ret_type =
                        Some(Ty::Struct(format!("Rec_{}", name)));
                    return Ok(());
                }
            }
        }
        if kinds.iter().all(|k| *k == "tuple-atom" || *k == "atom") {
            let mut atoms: Vec<String> = Vec::new();
            for s in &shapes {
                match s {
                    Shape::TupleAtom(a, _) => {
                        if !atoms.contains(a) {
                            atoms.push(a.clone());
                        }
                    }
                    Shape::Atom(a) => {
                        if !atoms.contains(a) {
                            atoms.push(a.clone());
                        }
                    }
                    _ => {}
                }
            }
            let all_ok_err = atoms.iter().all(|a| a == "ok" || a == "error");
            let has_ok_tuple = shapes.iter().any(|s| {
                matches!(s, Shape::TupleAtom(a, _) if a == "ok")
            });
            if all_ok_err && has_ok_tuple {
                self.add_struct(
                    "Res",
                    vec![
                        ("ok".to_string(), Ty::Bool),
                        ("v".to_string(), Ty::I64),
                        ("err".to_string(), Ty::I64),
                    ],
                )?;
                let info = self.fn_info_mut(key);
                info.out_scheme = Some("res".to_string());
                info.ret_type = Some(Ty::Res);
                for s in &shapes {
                    if let Shape::TupleAtom(a, rest) = s {
                        if a == "error" && !rest.is_empty() {
                            if let Node::Atom(r) = &rest[0] {
                                self.res_err_code(r);
                            }
                        }
                    }
                }
                return Ok(());
            }
            let out_name = self.out_struct_name(key);
            self.add_struct(
                &out_name,
                vec![
                    ("tag".to_string(), Ty::I64),
                    ("v".to_string(), Ty::I64),
                ],
            )?;
            let info = self.fn_info_mut(key);
            info.out_struct = Some(out_name.clone());
            info.ret_type = Some(Ty::Struct(out_name));
            info.out_scheme = Some("tagged".to_string());
            for a in atoms {
                if !info.atom_codes.iter().any(|(n, _)| n == &a) {
                    let c = info.atom_codes.len() as i64 + 1;
                    info.atom_codes.push((a, c));
                }
            }
            return Ok(());
        }
        if kinds == ["tuple-plain"] {
            let arity = match &shapes[0] {
                Shape::TuplePlain(items) => items.len(),
                _ => unreachable!(),
            };
            for s in &shapes {
                if let Shape::TuplePlain(items) = s {
                    if items.len() != arity {
                        return Err(Refusal::new(
                            "4012",
                            "result tuple arity differs".to_string(),
                        ));
                    }
                }
            }
            let out_name = self.out_struct_name(key);
            let rt = self.trace_get(key).map(|t| t.ret.clone());
            let mut elem_types: Option<Vec<Ty>> = None;
            if let Some(Ty::TupleVal(ts)) = rt {
                if ts.len() == arity {
                    elem_types = Some(ts);
                }
            }
            let mut fields = Vec::new();
            for i in 0..arity {
                let ft = match &elem_types {
                    Some(ts) => ts[i].clone(),
                    None => Ty::I64,
                };
                fields.push((format!("f{}", i), ft));
            }
            self.add_struct(&out_name, fields)?;
            let info = self.fn_info_mut(key);
            info.out_struct = Some(out_name.clone());
            info.ret_type = Some(Ty::Struct(out_name));
            info.out_scheme = Some("plain".to_string());
            return Ok(());
        }
        if kinds == ["scalar"] {
            let ret = self.trace_get(key).map(|t| t.ret.clone());
            // G18 (K1): a scalar function returning a map returns
            // the MapOut out-struct. All result shapes must be
            // map-typed; a mix refuses loudly (see map_result_shapes).
            let (all_map, any_map) = self.map_result_shapes(key, &shapes);
            if any_map && !all_map {
                return Err(Refusal::new(
                    "4012",
                    "mixed map and non-map results".to_string(),
                ));
            }
            if all_map {
                if let Some(Ty::Map(..)) = ret.clone() {
                    if let Some(Ty::Struct(mapout)) =
                        self.map_out_from_trace(&ret.clone().unwrap())?
                    {
                        let info = self.fn_info_mut(key);
                        info.out_struct = Some(mapout.clone());
                        info.ret_type = Some(Ty::Struct(mapout));
                        info.out_scheme = Some("map".to_string());
                        return Ok(());
                    }
                }
            }
            // G11 Item 5: a scalar function returning a list returns
            // the out-struct {vals, n} (the same convention
            // listrec uses), so the caller gets both the array and
            // its runtime length. The out-struct is only a return
            // carrier: call sites spill it into a temp and hand out
            // the (vals, n) pair (see lower_local_call).
            if let Some(Ty::List(e, n)) = ret.clone() {
                // G19 (Item 1): a list of 2-tuples (maps:to_list)
                // has element type TupleVal, which sla_type cannot
                // render — but the lowered elements are the map's
                // pair structs, so the out-struct uses the pair
                // struct for the traced (key, value) types. A pair
                // type with no pair struct keeps TupleVal and fails
                // at struct emission with 4012, as today.
                let mut e = match *e {
                    Ty::TupleVal(ts) if ts.len() == 2 => {
                        match (
                            crate::maps::map_field_ty(&ts[0]),
                            crate::maps::map_field_ty(&ts[1]),
                        ) {
                            (Some(kt), Some(vt)) => {
                                Ty::Struct(self.map_pair_struct(&kt, &vt)?)
                            }
                            _ => Ty::TupleVal(ts),
                        }
                    }
                    other => other,
                };
                // G26 (A): a list of char lists (strings) returned
                // by maps:keys/1 or maps:values/1 on a RUNTIME map
                // is stored as Bytes by the pair-struct layer
                // (map_out_from_trace maps List(I64) keys/values
                // to Bytes), while the tracer types it List(I64).
                // The out-struct must use Bytes, or the return
                // refuses 4011 against the emitter's List(Bytes).
                // A STATIC map keeps the char-list array form
                // (render_static_value), so only rewrite when every
                // clause returns a runtime keys/values result;
                // anything unrecognised keeps the 4011.
                if matches!(&e, Ty::List(inner, _) if **inner == Ty::I64)
                    && self.all_clauses_runtime_keys_values(key)
                {
                    e = Ty::Bytes;
                }
                let out_name = self.out_struct_name(key);
                // G34: a nested-list return carries its inner
                // lengths in `lens` fields (see nest_pair).
                let ret_ty = Ty::List(Box::new(e.clone()), n);
                let mut ofields = vec![
                    ("vals".to_string(), Ty::List(Box::new(e), n)),
                    ("n".to_string(), Ty::I64),
                ];
                for (fname, fty) in crate::nest_pair::lens_field_tys(&ret_ty) {
                    ofields.push((fname, fty));
                }
                self.add_struct(&out_name, ofields)?;
                let info = self.fn_info_mut(key);
                info.out_struct = Some(out_name.clone());
                info.ret_type = Some(Ty::Struct(out_name));
                info.out_scheme = Some("list".to_string());
                return Ok(());
            }
            // G42 (A2): a scalar function returning a flat hetero
            // list returns the out-struct {vals: [i64; N], n} (the
            // same carrier a uniform list return uses, with the
            // flat i64 array the hetero literal renders as).
            // ret_type becomes the out-struct; the caller rebuilds
            // the HeteroList type from the registry (see
            // hetero_out_structs). No lens fields: the inner
            // lengths are fixed in the type.
            if let Some(Ty::HeteroList(tys)) = ret.clone() {
                let out_name = self.out_struct_name(key);
                let n = tys.len();
                let ofields = vec![
                    ("vals".to_string(), Ty::List(Box::new(Ty::I64), n)),
                    ("n".to_string(), Ty::I64),
                ];
                self.add_struct(&out_name, ofields)?;
                self.hetero_out_structs.push((out_name.clone(), tys));
                let info = self.fn_info_mut(key);
                info.out_struct = Some(out_name.clone());
                info.ret_type = Some(Ty::Struct(out_name));
                info.out_scheme = Some("list".to_string());
                return Ok(());
            }
            // G25: a scalar function returning a Dual value returns
            // the out-struct triple {is_float, i, f} (the same
            // triple a Dual parameter travels as). ret_type stays
            // Dual so callers see a Dual value; the out-struct name
            // is recorded so the comparison can recognise the
            // triple (see dual_out_structs). The signature renders
            // the out-struct name, not sla_type(Dual).
            if ret == Some(Ty::Dual) {
                let out_name = self.out_struct_name(key);
                self.add_struct(
                    &out_name,
                    vec![
                        ("is_float".to_string(), Ty::Bool),
                        ("i".to_string(), Ty::I64),
                        ("f".to_string(), Ty::F64),
                    ],
                )?;
                self.dual_out_structs.push(out_name.clone());
                let info = self.fn_info_mut(key);
                info.out_struct = Some(out_name);
                info.ret_type = Some(Ty::Dual);
                info.out_scheme = Some("dual".to_string());
                return Ok(());
            }
            // G46: a scalar function returning a Tri value returns
            // the out-struct triple {is_int, i, f} (mirror of the
            // G25 Dual arm). ret_type stays Tri so callers see a
            // Tri value; the out-struct name is recorded so the
            // comparison can recognise the triple (see
            // tri_out_structs). The signature renders the
            // out-struct name, not sla_type(Tri).
            if ret == Some(Ty::Tri) {
                let out_name = self.out_struct_name(key);
                self.add_struct(
                    &out_name,
                    vec![
                        ("is_int".to_string(), Ty::Bool),
                        ("i".to_string(), Ty::I64),
                        ("f".to_string(), Ty::F64),
                    ],
                )?;
                self.tri_out_structs.push(out_name.clone());
                let info = self.fn_info_mut(key);
                info.out_struct = Some(out_name);
                info.ret_type = Some(Ty::Tri);
                info.out_scheme = Some("tri".to_string());
                return Ok(());
            }
            let info = self.fn_info_mut(key);
            info.out_scheme = Some("scalar".to_string());
            info.ret_type = ret;
            return Ok(());
        }
        Err(Refusal::new(
            "4012",
            format!("mixed result shapes for {}/{}", key.0, key.1),
        ))
    }
}
