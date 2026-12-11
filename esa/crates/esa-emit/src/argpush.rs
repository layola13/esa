//! Dual / tri / BL argument pushing for local calls (G25:
//! split out of call.rs — 700-line file cap).
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::value::{ Env };
use esa_ast::{ Code, FnInfo, Node, Refusal, Ty, Value };
use esa_ast::ty::{ float_lit };

impl Translator {
    /// Push the (flag, int slot, float slot) triple for one dual
    /// argument (G9 kind A; G24 kind B + pure-trace Dual; G25 kind
    /// T). Kind A: Int -> (true, n, float(n)), Float -> (false, 0,
    /// f). Kind B: Float -> (true, 0, f), Atom -> (false, code,
    /// 0.0) with the callee's input-atom code (same convention as
    /// a bare Atom argument). Kind T (tri): Int -> (true, n,
    /// float(n)), Float -> (false, 0, f), Atom -> (false, code,
    /// 0.0); the flag means "is int" and the i64 slot is 0 for a
    /// float (atom codes never 0), so the callee can tell all
    /// three forms apart. A lowered expr takes the matching slot;
    /// anything else — including an unguarded Dual value, which has
    /// no single slot — is refused 4011. G44: a Tri value forwards
    /// to a kind-T parameter as-is, and a kind-B Dual value forwards
    /// with a constant false flag (it holds only float/atom, never
    /// int); any other Dual form still refuses 4011.
    pub(crate) fn push_dual_triple(
        &mut self,
        kind: &str,
        a: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        info: &FnInfo,
        sla_args: &mut Vec<String>,
    ) -> Result<(), Refusal> {
        let sv = self.ev.ev(a, &mut Env::new()).ok();
        match &sv {
            Some(Value::Int(n)) if kind == "A" || kind == "T" => {
                sla_args.push("true".to_string());
                sla_args.push(n.to_string());
                sla_args.push(float_lit(*n as f64));
            }
            Some(Value::Float(f)) => {
                // Kind A: float is the second form; kind B: the
                // first; kind T: the second (flag means "is int").
                sla_args.push(if kind == "B" { "true" } else { "false" }.to_string());
                sla_args.push("0".to_string());
                sla_args.push(float_lit(*f));
            }
            Some(Value::Atom(name)) if kind == "B" || kind == "T" => {
                sla_args.push("false".to_string());
                sla_args.push(self.input_atom_code(info, name).to_string());
                sla_args.push("0.0".to_string());
            }
            _ => {
                let v = self.lower_expr(a, env, w, atoms, None)?;
                if (kind == "A" || kind == "T") && v.ty == Ty::I64 {
                    sla_args.push("true".to_string());
                    sla_args.push(v.code.as_str().to_string());
                    sla_args.push(format!("({} as f64)", v.code.as_str()));
                } else if v.ty == Ty::F64 {
                    sla_args.push(if kind == "B" { "true" } else { "false" }.to_string());
                    sla_args.push("0".to_string());
                    sla_args.push(v.code.as_str().to_string());
                } else if (kind == "B" || kind == "T") && v.ty == Ty::Atom {
                    sla_args.push("false".to_string());
                    sla_args.push(v.code.as_str().to_string());
                    sla_args.push("0.0".to_string());
                } else if kind == "T" && v.ty == Ty::Tri {
                    // G44: a Tri value forwards to a Tri parameter
                    // as-is — the flag is the istr_ code the value
                    // was dummy-bound to, and the int/float slots
                    // follow from the parameter name. A non-flag
                    // code (e.g. a struct-carried value) refuses
                    // loudly instead of panicking in as_str().
                    let Code::Str(flag) = &v.code else {
                        return Err(Refusal::new(
                            "4011",
                            "tri value has no flag form".to_string(),
                        ));
                    };
                    let Some(nm) = flag.strip_prefix("istr_") else {
                        return Err(Refusal::new(
                            "4011",
                            "tri value has no flag form".to_string(),
                        ));
                    };
                    sla_args.push(flag.to_string());
                    sla_args.push(Self::dual_int_name(nm));
                    sla_args.push(Self::dual_float_name(nm));
                } else if kind == "T" && v.ty == Ty::Dual {
                    // G44: a kind-B Dual value forwards to a Tri
                    // parameter with a constant false flag — a Dual
                    // holds only float/atom, never int, so istr_
                    // ("is int") is always false; the int/float
                    // slots travel unchanged (float: i == 0, atom:
                    // i == code). Only an isfa_ flag qualifies; any
                    // other Dual form keeps the 4011 refusal below.
                    let Code::Str(flag) = &v.code else {
                        return Err(Refusal::new(
                            "4011",
                            "cannot pass unguarded dual value".to_string(),
                        ));
                    };
                    let Some(nm) = flag.strip_prefix("isfa_") else {
                        return Err(Refusal::new(
                            "4011",
                            "cannot pass unguarded dual value".to_string(),
                        ));
                    };
                    sla_args.push("false".to_string());
                    sla_args.push(Self::dual_int_name(nm));
                    sla_args.push(Self::dual_float_name(nm));
                } else if kind == "B" && v.ty == Ty::Dual {
                    // G45: a pure-trace Dual value forwards to a
                    // kind-B parameter as-is — the value IS a
                    // kind-B triple (flag isfa_, int/float slots),
                    // so the flag travels unchanged; only an isfa_
                    // flag qualifies, any other Dual form keeps the
                    // 4011 refusal below.
                    let Code::Str(flag) = &v.code else {
                        return Err(Refusal::new(
                            "4011",
                            "cannot pass unguarded dual value".to_string(),
                        ));
                    };
                    let Some(nm) = flag.strip_prefix("isfa_") else {
                        return Err(Refusal::new(
                            "4011",
                            "cannot pass unguarded dual value".to_string(),
                        ));
                    };
                    sla_args.push(flag.to_string());
                    sla_args.push(Self::dual_int_name(nm));
                    sla_args.push(Self::dual_float_name(nm));
                } else if v.ty == Ty::Dual {
                    return Err(Refusal::new(
                        "4011",
                        "cannot pass unguarded dual value".to_string(),
                    ));
                } else {
                    let msg = if kind == "A" {
                        "dual param needs int/float value"
                    } else if kind == "T" {
                        "dual param needs int/float/atom value"
                    } else {
                        "dual param needs float/atom value"
                    };
                    return Err(Refusal::new("4011", msg.to_string()));
                }
            }
        }
        Ok(())
    }

    /// Push the four slots for one BL argument (G25 kind BL):
    /// (flag isbin, Bytes slot, list array, list len). A Bytes
    /// value travels as (true, bytes, zeroed array, 0); a List
    /// value as (false, bytes_new(), arr, len). Anything else is
    /// refused 4011 — a string is a list, never a binary, and
    /// must not be coerced into one (that coercion was the G19
    /// silent miscompilation: is_binary("a") read true).
    pub(crate) fn push_bl_slots(
        &mut self,
        j: usize,
        a: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        info: &FnInfo,
        sla_args: &mut Vec<String>,
    ) -> Result<(), Refusal> {
        let lt = info
            .bl_list_ty(j)
            .unwrap_or(Ty::List(Box::new(Ty::I64), 1));
        let sv = self.ev.ev(a, &mut Env::new()).ok();
        if let Some(Value::Bytes(bs)) = &sv {
            let t = self.bytes_from_static(&Value::Bytes(bs.clone()), w)?;
            sla_args.push("true".to_string());
            sla_args.push(t);
            sla_args.push(self.zero_expr(&lt));
            sla_args.push("0".to_string());
            return Ok(());
        }
        let v = self.lower_expr(a, env, w, atoms, None)?;
        if let (Code::Pair(_, _), Some(Value::Bytes(bytes))) = (&v.code, &v.statik) {
            // Bound literal: a byte array layout still uses the binary
            // side of the existing BL ABI. No array indexing is needed.
            let mut cur = self.tmp();
            w.w(&format!("let {} = bytes_new();", cur));
            for &byte in bytes {
                let next = self.tmp();
                w.w(&format!("let {} = bytes_push(&{}, {}u8);", next, cur, byte));
                cur = next;
            }
            sla_args.push("true".to_string());
            sla_args.push(cur);
            sla_args.push(self.zero_expr(&lt));
            sla_args.push("0".to_string());
            return Ok(());
        }
        if v.ty == Ty::Bytes {
            sla_args.push("true".to_string());
            sla_args.push(v.code.as_str().to_string());
            sla_args.push(self.zero_expr(&lt));
            sla_args.push("0".to_string());
        } else if matches!(v.ty, Ty::List(..)) {
            let (arr, len) = match &v.code {
                Code::Pair(arr, len) => (arr.clone(), len.clone()),
                _ => {
                    return Err(Refusal::new(
                        "4011",
                        "list argument to binary/list param has no array form"
                            .to_string(),
                    ));
                }
            };
            sla_args.push("false".to_string());
            sla_args.push("bytes_new()".to_string());
            sla_args.push(arr);
            sla_args.push(len);
        } else {
            return Err(Refusal::new(
                "4011",
                "binary/list param needs binary or list value".to_string(),
            ));
        }
        Ok(())
    }

    /// G39: push one array argument for a hetero-list parameter.
    /// The callee declares a single `[i64; N]` parameter (the
    /// length is static, fixed by the type -- see sla_type), so a
    /// Pair-coded value contributes its array part (elem_code);
    /// anything else refuses 4011. Without this, passing a hetero
    /// list (literal or variable) to a function panicked in
    /// as_str() at the generic call-site path.
    pub(crate) fn push_hetero_arg(
        &mut self,
        a: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        want: &Ty,
        sla_args: &mut Vec<String>,
    ) -> Result<(), Refusal> {
        let v = self.lower_expr(a, env, w, atoms, Some(want))?;
        if !matches!(v.ty, Ty::HeteroList(_)) {
            return Err(Refusal::new(
                "4011",
                "hetero param got non-hetero".to_string(),
            ));
        }
        sla_args.push(crate::expr::elem_code(&v)?);
        Ok(())
    }

}
