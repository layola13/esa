//! Union parameter support (G53 D2): a container|scalar parameter
//! travels as (flag iscont_<nm>, container payload, scalar i64,
//! scalar f64); the flag means "is the container side". The guard
//! predicates read the flag (and the scalar slots); the call site
//! pushes the slots. fnlower.rs keeps thin hooks here (it sits at
//! 679 lines; the guard arms live in this file, not there).
use crate::expr::VEnv;
use crate::{Translator, Writer};
use esa_ast::{Code, FnInfo, Node, Refusal, Ty, Val};

impl Translator {
    /// Flag name for a union parameter `nm` (G53 D2). The scalar
    /// slots reuse the dual slot names (<nm>_i, <nm>_f).
    pub(crate) fn union_flag_name(nm: &str) -> String {
        format!("iscont_{}", nm)
    }

    /// Container/scalar predicates on a Union var (see
    /// guard_type_pred). The clause-env binding carries the SLA
    /// parameter name as the code, so the flag is derived from it
    /// here: the container predicate matching the container side
    /// reads the flag, other container predicates are false,
    /// numeric predicates read the negated flag when the scalar
    /// side is of that kind, is_atom the negated flag plus a
    /// nonzero i64 slot (atom codes are never 0).
    pub(crate) fn union_type_pred(&self, name: &str, v: &Val) -> Result<String, Refusal> {
        let (c, s) = match &v.ty {
            Ty::Union(c, s) => (c, s),
            _ => unreachable!(),
        };
        let Code::Str(nm) = &v.code else {
            return Err(Refusal::new(
                "4011",
                "union guard on non-variable value".to_string(),
            ));
        };
        let flag = Self::union_flag_name(nm);
        Ok(match name {
            "is_list" if matches!(**c, Ty::List(..)) => flag.clone(),
            "is_tuple" if matches!(**c, Ty::TupleVal(_)) => flag.clone(),
            "is_map" if self.is_map_out_ty(c) => flag.clone(),
            "is_atom" if **s == Ty::Atom => {
                let i = Self::dual_int_name(nm);
                format!("(!{} && {} != 0)", flag, i)
            }
            "is_integer" if **s == Ty::I64 => format!("(!{})", flag),
            "is_float" if **s == Ty::F64 => format!("(!{})", flag),
            "is_number" if matches!(**s, Ty::I64 | Ty::F64) => format!("(!{})", flag),
            _ => "false".to_string(),
        })
    }

    /// Numeric predicates on a Union var in guard position (see
    /// lower_guard): the same flag logic as union_type_pred.
    pub(crate) fn union_num_pred(&self, name: &str, v: &Val) -> Result<String, Refusal> {
        self.union_type_pred(name, v)
    }

    /// Push the (tag, payload) pair for a 2-tuple literal argument
    /// (G53 D2): the tag is the callee's input-atom code, the payload
    /// is lowered and coerced to `pt` (an atom payload takes the
    /// callee's input-atom code, as in the TupleVal arm). Shared by
    /// the plain TupleVal arm in call.rs and the union tuple
    /// container below — one definition, two call sites.
    pub(crate) fn push_tuple_literal(
        &mut self,
        items: &[Node],
        info: &FnInfo,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        pt: &Ty,
        sla_args: &mut Vec<String>,
    ) -> Result<(), Refusal> {
        if items.len() != 2 {
            return Err(Refusal::new("4012", "tuple argument must be a 2-tuple".to_string()));
        }
        let Node::Atom(tag_name) = &items[0] else {
            return Err(Refusal::new(
                "4012",
                "tuple argument must start with a tag atom".to_string(),
            ));
        };
        sla_args.push(self.input_atom_code(info, tag_name).to_string());
        if let Node::Atom(pa) = &items[1] {
            sla_args.push(self.input_atom_code(info, pa).to_string());
            return Ok(());
        }
        let pv = self.lower_expr(&items[1], env, w, atoms, None)?;
        let pv = self.coerce(&pv, pt)?;
        let Code::Str(s) = &pv.code else {
            return Err(Refusal::new(
                "4012",
                "tuple payload is not a scalar value".to_string(),
            ));
        };
        sla_args.push(s.clone());
        Ok(())
    }

    /// Push the (flag, container payload, scalar i64, scalar f64)
    /// slots for one union argument (G53 D2). The value's form
    /// decides the flag: a value of the container side pushes
    /// flag=true with the container payload and zero scalar slots;
    /// any other value pushes flag=false with the container zero
    /// form and the scalar slots filled from the value when it is a
    /// scalar (I64/F64/Atom), zeroed otherwise (the value is dead
    /// there — only the flag is read). Anything that is neither the
    /// container side nor a pushable scalar is refused loudly.
    /// List stage: only the list container is pushed; a tuple/map
    /// container is refused 4012 until its stage.
    /// Push the (flag, container payload, scalar i64, scalar f64)
    /// slots for one union argument (G53 D2). A value of the
    /// container side pushes flag=true with the container payload
    /// and zero scalar slots; any other value pushes flag=false
    /// with the container zero form and the scalar slots filled
    /// from the value when it is a scalar (I64/F64/Atom), zeroed
    /// otherwise (the value is dead there — only the flag is read).
    /// Each branch mirrors its plain arm in call.rs and lowers the
    /// argument exactly once (a TupleVal container is never lowered
    /// whole — its literal path lowers the payload only). A branch
    /// that declines the container value sets `v` and falls through
    /// to the scalar path below.
    pub(crate) fn push_union_slots(
        &mut self,
        a: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        info: &FnInfo,
        union_ty: &Ty,
        sla_args: &mut Vec<String>,
    ) -> Result<(), Refusal> {
        let c = match union_ty {
            Ty::Union(c, _) => c,
            _ => unreachable!(),
        };
        // The lowered argument, set by the branch that declines
        // the container value (exactly one lowering per argument).
        let v: Option<Val>;
        if let Ty::List(_, want_n) = c.as_ref() {
            // Lower against the container type (the List arm's
            // padding/coercion); the List arm lowers scalars with
            // a list want and they come back unchanged.
            let lv = self.lower_expr(a, env, w, atoms, Some(c))?;
            if matches!(lv.ty, Ty::List(..)) {
                let (arr, ln) = match &lv.code {
                    Code::Pair(a, l) => (a.clone(), l.clone()),
                    _ => unreachable!(),
                };
                let got_n = match &lv.ty {
                    Ty::List(_, n) => *n,
                    _ => unreachable!(),
                };
                if got_n < *want_n && !arr.starts_with('[') {
                    return Err(Refusal::new(
                        "4012",
                        "list argument shorter than the traced parameter size".to_string(),
                    ));
                }
                sla_args.push("true".to_string());
                sla_args.push(arr);
                sla_args.push(ln);
                sla_args.push("0".to_string());
                sla_args.push("0.0".to_string());
                return Ok(());
            }
            v = Some(lv);
        } else if let Ty::TupleVal(ts) = c.as_ref() {
            // Tuple stage: mirror the TupleVal arm in call.rs — a
            // tuple literal pushes its tag (the callee's
            // input-atom code) plus the coerced payload (see
            // push_tuple_literal); a forwarded (tag, payload) pair
            // pushes as-is.
            if ts.len() != 2 || ts[0] != Ty::Atom {
                return Err(Refusal::new(
                    "4012",
                    "tuple parameter without a leading tag atom is not supported".to_string(),
                ));
            }
            let pt = ts[1].clone();
            if let Node::Tuple(items) = a {
                sla_args.push("true".to_string());
                self.push_tuple_literal(items, info, env, w, atoms, &pt, sla_args)?;
                sla_args.push("0".to_string());
                sla_args.push("0.0".to_string());
                return Ok(());
            }
            let lv = self.lower_expr(a, env, w, atoms, None)?;
            if let Ty::TupleVal(_) = lv.ty {
                if let Code::Pair(t, p) = &lv.code {
                    sla_args.push("true".to_string());
                    sla_args.push(t.clone());
                    sla_args.push(p.clone());
                    sla_args.push("0".to_string());
                    sla_args.push("0.0".to_string());
                    return Ok(());
                }
            }
            v = Some(lv);
        } else if self.is_map_out_ty(c) {
            // Map stage: mirror the MapOut arm in call.rs — a map
            // value widens to the wanted capacity; a non-map value
            // is the scalar case.
            let lv = self.lower_expr(a, env, w, atoms, None)?;
            if self.is_map_out_ty(&lv.ty) {
                let Ty::Struct(want_name) = c.as_ref() else { unreachable!() };
                let code = self.widen_map_arg(&lv, want_name, w)?;
                sla_args.push("true".to_string());
                sla_args.push(code);
                sla_args.push("0".to_string());
                sla_args.push("0.0".to_string());
                return Ok(());
            }
            v = Some(lv);
        } else {
            return Err(Refusal::new(
                "4012",
                "union container side not yet supported".to_string(),
            ));
        }
        // Scalar path: flag=false, the container zero form, and
        // the scalar slots from the value (a non-scalar value other
        // than the container side is dead here — zeroed).
        let v = v.unwrap();
        sla_args.push("false".to_string());
        if let Ty::List(et, n) = c.as_ref() {
            let z = self.zero_expr(et);
            // muse 48588: repeat form at every capacity (also the
            // typed-empty form at n == 0, as in lit.rs).
            sla_args.push(crate::nest_pair::repeat_array(&z, *n));
            sla_args.push("0".to_string());
        } else if let Ty::TupleVal(ts) = c.as_ref() {
            sla_args.push("0".to_string());
            sla_args.push(self.zero_expr(&ts[1]));
        } else if self.is_map_out_ty(c) {
            sla_args.push(self.zero_map_value(c)?);
        } else {
            unreachable!();
        }
        let (si, sf) = match (&v.ty, &v.code) {
            (Ty::F64, Code::Str(s)) => ("0".to_string(), s.clone()),
            (Ty::I64 | Ty::Atom, Code::Str(s)) => (s.clone(), "0.0".to_string()),
            (Ty::I64 | Ty::F64 | Ty::Atom, _) => {
                return Err(Refusal::new(
                    "4012",
                    "union scalar argument is not a scalar value".to_string(),
                ));
            }
            _ => ("0".to_string(), "0.0".to_string()),
        };
        sla_args.push(si);
        sla_args.push(sf);
        Ok(())
    }
}
