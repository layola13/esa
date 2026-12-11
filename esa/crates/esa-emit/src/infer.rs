//! Param-type inference for one function (split out of lib.rs, G53):
//! infer_fn_types — trace/guards -> param_types, output layout.
//! The fwd widening pass (fwd.rs) runs after infer(); this file holds
//! the moved function unchanged (D2 adds the Union container-side
//! conversion in its own step).

use crate::Translator;
use esa_ast::{ FnKey, Node, Refusal, Ty };

impl Translator {
    pub(crate) fn infer_fn_types(&mut self, key: &FnKey) -> Result<(), Refusal> {
        // G4 item 3: a function referenced only via `fun name/arity`
        // has no trace to infer param types from, and it is never
        // emitted standalone (its body is inlined at the capture
        // sites), so there is nothing to infer.
        if self.funref_only.contains(key) {
            return Ok(());
        }
        let clauses = self.module.get_func(key).unwrap().clone();
        let tr = self.trace_get(key).cloned();
        let tr_args: Vec<Ty> = tr.as_ref().map(|t| t.args.clone()).unwrap_or_default();
        let tr_ret: Ty = tr.as_ref().map(|t| t.ret.clone()).unwrap_or(Ty::Unknown);
        // guards: is_integer/is_float on a param -> dual representation
        for cl in &clauses {
            if let Some(guard) = &cl.guard {
                for t in guard {
                    self.guard_dual(t, &cl.args, key);
                }
            }
        }
        // G25: a three-form param is Tri now, not a refusal (see
        // is_tri in val.rs). For a BL param, recover the List type
        // its list form carries (the tracer's arg-join loses it
        // when the first-seen type is Bytes).
        self.collect_bl_list_ty(key)?;
        let kind = self.fn_info(key).kind.clone();
        match kind.as_str() {
            "struct" => {
                self.derive_input_layout(key)?;
                self.derive_output_layout(key)?;
                return Ok(());
            }
            "listrec" => {
                let t = tr_args.get(0).cloned().unwrap_or(Ty::Unknown);
                let (_et, _n) = match &t {
                    Ty::List(e, n) => ((**e).clone(), *n),
                    _ => {
                        return Err(Refusal::new(
                            "4011",
                            format!("listrec {}/{} arg not a list", key.0, key.1),
                        ))
                    }
                };
                self.fn_info_mut(key).param_types = vec![t];
                if !matches!(&tr_ret, Ty::List(_, _)) {
                    return Err(Refusal::new(
                        "4011",
                        format!("listrec {}/{} result not a list", key.0, key.1),
                    ));
                }
                let (ret_et, ret_n) = match &tr_ret {
                    Ty::List(e, n) => ((**e).clone(), *n),
                    _ => unreachable!(),
                };
                let out_name = self.out_struct_name(key);
                self.add_struct(
                    &out_name,
                    vec![
                        ("vals".to_string(), Ty::List(Box::new(ret_et), ret_n)),
                        ("n".to_string(), Ty::I64),
                    ],
                )?;
                let info = self.fn_info_mut(key);
                info.out_struct = Some(out_name.clone());
                info.ret_type = Some(Ty::Struct(out_name));
                return Ok(());
            }
            "binctor" => {
                let info = self.fn_info_mut(key);
                info.param_types = tr_args;
                info.ret_type = Some(tr_ret);
                return Ok(());
            }
            "binmatch" => {
                self.fn_info_mut(key).param_types = vec![Ty::Bytes];
                self.derive_output_layout(key)?;
                return Ok(());
            }
            "actor_server" | "actor_client" => {
                let mut param_types = Vec::new();
                for p in &clauses[0].args {
                    if let Node::Var(v) = p {
                        if v.starts_with('_') {
                            continue;
                        }
                    }
                    param_types.push(Ty::I64);
                }
                let info = self.fn_info_mut(key);
                info.param_types = param_types;
                info.ret_type = Some(Ty::I64);
                return Ok(());
            }
            _ => {}
        }
        // scalar: param types from trace (or dual from guards)
        // G14 (C2): link-target parameters are pids (i64 codes) —
        // the trace cannot see them, so type them I64 directly.
        let pid_params = self.pid_param_idxs(key);
        for j in 0..clauses[0].args.len() {
            // G46: guard set exactly {is_integer, is_atom} is a
            // Tri parameter, not Dual — push Ty::Tri so is_tri
            // holds via param_types (third arm).
            if self.fn_info(key).is_int_atom_param(j) {
                self.fn_info_mut(key).param_types.push(Ty::Tri);
                continue; // tri, handled in sla_params
            }
            if self.fn_info(key).is_int_param(j).is_some() {
                // G24: a dual param occupies its position with a
                // Dual placeholder (the old `continue` skipped the
                // push, shifting later param_types indices).
                // G52 (D3): a trace-Tri (atom call sites) widens
                // guard-Dual to Tri — the atom sites hit the
                // catch-all, so the param takes all three forms.
                self.fn_info_mut(key).param_types.push(if tr_args.get(j) == Some(&Ty::Tri) { Ty::Tri } else { Ty::Dual });
                continue; // dual/tri, handled in sla_params
            }
            let t = if pid_params.contains(&j) {
                Ty::I64
            } else {
                tr_args.get(j).cloned().unwrap_or(Ty::Unknown)
            };
            if t == Ty::Unknown {
                return Err(Refusal::new(
                    "4011",
                    format!("no type for {}/{} param {}", key.0, key.1, j),
                ));
            }
            // G18 (K1): only a tagged map trace gets a MapOut.
            let t = self.map_out_from_trace(&t)?.unwrap_or(t);
            // G53 (D2, Map stage): a Union whose container side is
            // a map converts to the MapOut struct.
            let t = match &t {
                Ty::Union(c, s) => match self.map_out_from_trace(c)? {
                    Some(m) => Ty::Union(Box::new(m), s.clone()),
                    None => t,
                },
                _ => t,
            };
            self.fn_info_mut(key).param_types.push(t);
        }
        self.derive_output_layout(key)?;
        // G11 Item 1: if the trace return is Unknown (deep recursion
        // truncated the trace), derive the scalar return type from
        // the clause structure. List/non-scalar results are never
        // derived here — only the trace can size them (Item 4).
        let ret_unknown =
            matches!(self.fn_info(key).ret_type, None | Some(Ty::Unknown));
        if ret_unknown {
            if let Some(t) = self.derive_scalar_ret(key) {
                self.fn_info_mut(key).ret_type = Some(t);
            }
        }
        if self.fn_info(key).ret_type.is_none() {
            self.fn_info_mut(key).ret_type = Some(tr_ret);
        }
        Ok(())
    }
}
