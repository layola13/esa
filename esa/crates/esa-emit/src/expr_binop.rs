//! Binary-op lowering (split out of expr.rs, G51): lower_binop —
//! andalso/orelse/and/or, arithmetic, comparisons, and the Dual/Tri
//! struct arms. lower_expr stays in expr.rs.

use crate::expr::{ VEnv, py_str_value };
use crate::{ Translator, Writer };
use esa_ast::value::Env;
use esa_ast::{ Code, Node, Refusal, Ty, Val, Value };

impl Translator {
    pub(crate) fn lower_binop(
        &mut self,
        op: &str,
        l_node: &Node,
        r_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        if matches!(op, "andalso" | "orelse" | "and" | "or") {
            let l = self.lower_expr(l_node, env, w, atoms, None)?;
            // G41 C: the right operand of andalso/orelse is
            // short-circuited at runtime, so lowering it eagerly
            // into the same statement block would run its
            // statements (notably a Dual float-form guard) even
            // when the left operand already decides the result
            // (G27 marked the position unsafe and Dual arithmetic
            // there refused 4011). Lower it into a fresh writer
            // instead, without marking the position unsafe: with
            // no statements it inlines as before; with statements
            // it runs behind a branch on the left operand, with a
            // tmp defaulting false for andalso and true for
            // orelse. Deferring the statements is semantically
            // correct for short-circuit operators (the right side
            // must not run when the left decides) and also fixes
            // eager evaluation of any side-effecting right side.
            // `and`/`or` evaluate both sides, so they stay eager.
            // The guard_unsafe field and the expr.rs refusal below
            // stay as a defensive backstop.
            if matches!(op, "andalso" | "orelse") {
                let mut w_r = Writer::new();
                let r = self.lower_expr(r_node, env, &mut w_r, atoms, None)?;
                let sop = if op == "andalso" { "&&" } else { "||" };
                if w_r.lines.is_empty() {
                    return Ok(Val::new(
                        Code::Str(format!(
                            "({} {} {})",
                            l.code.as_str(),
                            sop,
                            r.code.as_str()
                        )),
                        Ty::Bool,
                        None,
                    ));
                }
                let tmp = self.tmp();
                let def = if op == "andalso" { "false" } else { "true" };
                w.w(&format!("let {} = {};", tmp, def));
                let cond = if op == "andalso" {
                    l.code.as_str().to_string()
                } else {
                    format!("(!{})", l.code.as_str())
                };
                w.open(&format!("if ({})", cond));
                w.lines.extend(w_r.lines);
                w.w(&format!("{} = {};", tmp, r.code.as_str()));
                w.close();
                return Ok(Val::new(Code::Str(tmp), Ty::Bool, None));
            }
            let r = self.lower_expr(r_node, env, w, atoms, None)?;
            let sop = if op == "and" { "&&" } else { "||" };
            return Ok(Val::new(
                Code::Str(format!(
                    "({} {} {})",
                    l.code.as_str(),
                    sop,
                    r.code.as_str()
                )),
                Ty::Bool,
                None,
            ));
        }
        if matches!(
            op,
            "==" | "/=" | "=:= " | "=:=" | "=/=" | "=<" | "<" | ">" | ">="
        ) {
            let mut l = self.lower_expr(l_node, env, w, atoms, None)?;
            let mut r = self.lower_expr(r_node, env, w, atoms, None)?;
            // G19 (Item 6): a binary literal lowers to a char-list
            // Pair (lower_bin's static path), but its value is a
            // Bytes — normalize a Bin operand node into a Bytes temp
            // (via bytes_from_static) so the Bytes checks below see
            // it. A variable bound to a static binary keeps the
            // char-list type; only dynamic binaries and literals take
            // the bytes_eq path.
            if matches!(l_node, Node::Bin { .. }) {
                if let Ok(Value::Bytes(bs)) = self.ev.ev(l_node, &mut Env::new()) {
                    let t = self.bytes_from_static(&Value::Bytes(bs.clone()), w)?;
                    l = Val::new(Code::Str(t), Ty::Bytes, Some(Value::Bytes(bs)));
                }
            }
            if matches!(r_node, Node::Bin { .. }) {
                if let Ok(Value::Bytes(bs)) = self.ev.ev(r_node, &mut Env::new()) {
                    let t = self.bytes_from_static(&Value::Bytes(bs.clone()), w)?;
                    r = Val::new(Code::Str(t), Ty::Bytes, Some(Value::Bytes(bs)));
                }
            }
            // G50 (B): record string field vs char-list literal —
            // compare contents, not term order (see
            // record_field_bytes_operand).
            self.record_field_bytes_operand(l_node, &l, &mut r, env, w)?;
            self.record_field_bytes_operand(r_node, &r, &mut l, env, w)?;
            let lt = l.ty.clone();
            let rt = r.ty.clone();
            // G19 (Item 6): Bytes equality goes through bytes_eq (a
            // Bytes value has no == form in .sla; calling as_str()
            // on a Bytes operand panicked the emitter, e.g.
            // <<"a">> == <<"a">> crashed). A list operand (Pair/Slice
            // code) likewise has no scalar == form and is refused
            // loudly instead of panicking (e.g. "a" == "b" crashed
            // the same way).
            // G21 (Items 1-2): Bytes ordering goes through bytes_cmp,
            // and a mixed binary/non-binary comparison folds by
            // Erlang term order (bitstring is maximal).
            // G23: Bytes / ByteSlice comparisons live in
            // slice_mat::lower_binary_comparison (moved here
            // from this arm so expr.rs stays under 700 lines).
            if lt == Ty::Bytes || rt == Ty::Bytes
                || matches!(lt, Ty::ByteSlice(..))
                || matches!(rt, Ty::ByteSlice(..))
            {
                return self.lower_binary_comparison(op, l, r, w);
            }
            // G25: a Dual return triple (a call result typed
            // Struct(<Fn>Out)) compares by its fields — see
            // slice_mat::lower_dual_struct_comparison.
            // G46: a Tri return triple compares by its fields
            // instead — see slice_tri::lower_tri_struct_comparison
            // (equality only; Tri ordering refuses 4012 there).
            if self.is_tri_out(&l) || self.is_tri_out(&r) {
                return self.lower_tri_struct_comparison(op, l, r, w);
            }
            if matches!(&lt, Ty::Struct(s) if self.dual_out_structs.iter().any(|n| n == s))
                || matches!(&rt, Ty::Struct(s) if self.dual_out_structs.iter().any(|n| n == s))
            {
                return self.lower_dual_struct_comparison(op, l, r, w);
            }
            // G28: element-wise list equality (==, /=) — see
            // list_eq::lower_list_comparison. Anything else on a
            // list operand still refuses 4012 there.
            if matches!(l.code, Code::Pair(..) | Code::Slice(..))
                || matches!(r.code, Code::Pair(..) | Code::Slice(..))
            {
                return self.lower_list_comparison(op, l, r, w, atoms);
            }
            // G24: a Dual-typed operand has no single value to
            // compare — its flag/slots only make sense after a guard
            // discriminates the form. Refuse loudly instead of
            // comparing the flag (the dummy's code).
            if lt == Ty::Dual || rt == Ty::Dual {
                return Err(Refusal::new(
                    "4012",
                    "comparison on dual value not supported".to_string(),
                ));
            }
            // G46: same for a pure-trace Tri value — its istr_
            // flag code is not a value to compare either.
            if lt == Ty::Tri || rt == Ty::Tri {
                return Err(Refusal::new(
                    "4012",
                    "comparison on tri value not supported".to_string(),
                ));
            }
            // G52 (E): map equality — a MapOut struct has no `==`
            // form in .sla (struct `==` fails sa-test with
            // TypeMismatch); compare field-wise instead (see
            // maps_ops::lower_map_comparison). A map against a
            // non-map is never equal (Erlang term order).
            if self.is_map_out_ty(&lt) || self.is_map_out_ty(&rt) {
                return self.lower_map_comparison(op, &l, &r, w);
            }
            // G24: a number vs an atom never compares equal (Erlang
            // term order: number < atom). The old path coerced both
            // to i64, so (1.5 as i64) == atom-code read true whenever
            // the code coincided with the truncated float
            // (q_dual_dual's emitted clause 1: 1 == 1). Fold
            // constants instead; Atom-vs-Atom still takes the coerce
            // path below (code equality is correct there).
            if (matches!(lt, Ty::I64 | Ty::F64) && rt == Ty::Atom)
                || (lt == Ty::Atom && matches!(rt, Ty::I64 | Ty::F64))
            {
                let num_left = matches!(lt, Ty::I64 | Ty::F64);
                let c = match op {
                    "==" | "=:= " | "=:" | "=:=" => false,
                    "/=" | "=/=" => true,
                    "<" | "=<" => num_left,
                    ">" | ">=" => !num_left,
                    _ => unreachable!(),
                };
                return Ok(Val::new(
                    Code::Str(c.to_string()),
                    Ty::Bool,
                    None,
                ));
            }
            if matches!(lt, Ty::I64 | Ty::F64) && matches!(rt, Ty::I64 | Ty::F64) {
                let t = if lt == Ty::F64 || rt == Ty::F64 {
                    Ty::F64
                } else {
                    Ty::I64
                };
                l = self.coerce(&l, &t)?;
                r = self.coerce(&r, &t)?;
            } else if lt == Ty::Atom || rt == Ty::Atom {
                l = self.coerce(&l, &Ty::I64)?;
                r = self.coerce(&r, &Ty::I64)?;
            }
            let m = match op {
                "==" => "==",
                "/=" => "!=",
                "=:=" | "=:= " => "==",
                "=/=" => "!=",
                "=<" => "<=",
                "<" => "<",
                ">" => ">",
                ">=" => ">=",
                _ => unreachable!(),
            };
            return Ok(Val::new(
                Code::Str(format!(
                    "({} {} {})",
                    l.code.as_str(),
                    m,
                    r.code.as_str()
                )),
                Ty::Bool,
                None,
            ));
        }
        if op == "++" {
            let l = self.lower_expr(l_node, env, w, atoms, None)?;
            let r = self.lower_expr(r_node, env, w, atoms, None)?;
            if let (Some(ls), Some(rs)) = (&l.statik, &r.statik) {
                if let (Value::List(lv), Value::List(rv)) = (ls, rs) {
                    let mut vals = lv.clone();
                    vals.extend(rv.iter().cloned());
                    let et = match &l.ty {
                        Ty::List(e, _) => (**e).clone(),
                        _ => Ty::I64,
                    };
                    let arr = format!(
                        "[{}]",
                        vals.iter().map(py_str_value).collect::<Result<Vec<_>, _>>()?.join(", ")
                    );
                    return Ok(Val::new(
                        Code::Pair(arr, vals.len().to_string()),
                        Ty::List(Box::new(et), vals.len()),
                        Some(Value::List(vals)),
                    ));
                }
            }
            return Err(Refusal::new("4012", "++ on non-static lists".to_string()));
        }
        if op == "--" {
            return Err(Refusal::new(
                "4012",
                "-- not supported in this subset".to_string(),
            ));
        }
        if matches!(op, "+" | "-" | "*" | "/" | "div" | "rem") {
            let mut l = self.lower_expr(l_node, env, w, atoms, None)?;
            let mut r = self.lower_expr(r_node, env, w, atoms, None)?;
            // G27 (B): a Dual return triple used unguarded in
            // arithmetic (+, -, *, / only; div/rem keep the old
            // 4011): guard the float form at statement level,
            // then use its .f slot as the F64 operand. The call
            // result is already materialized as a let tN temp, so
            // guard and use share one value with no re-evaluation.
            // In a short-circuit position the guard would run even
            // when the value is never used — refuse loudly there.
            if matches!(op, "+" | "-" | "*" | "/")
                && (self.is_dual_out(&l) || self.is_dual_out(&r))
            {
                if self.guard_unsafe > 0 {
                    return Err(Refusal::new(
                        "4011",
                        "unguarded dual arithmetic in short-circuit position not supported"
                            .to_string(),
                    ));
                }
                self.dual_arith_operand(&mut l, w);
                self.dual_arith_operand(&mut r, w);
            }
            if op == "/" {
                l = self.coerce(&l, &Ty::F64)?;
                r = self.coerce(&r, &Ty::F64)?;
                return Ok(Val::new(
                    Code::Str(format!("({} / {})", l.code.as_str(), r.code.as_str())),
                    Ty::F64,
                    None,
                ));
            }
            if op == "div" {
                l = self.coerce(&l, &Ty::I64)?;
                r = self.coerce(&r, &Ty::I64)?;
                return Ok(Val::new(
                    Code::Str(format!("({} / {})", l.code.as_str(), r.code.as_str())),
                    Ty::I64,
                    None,
                ));
            }
            if op == "rem" {
                l = self.coerce(&l, &Ty::I64)?;
                r = self.coerce(&r, &Ty::I64)?;
                return Ok(Val::new(
                    Code::Str(format!("({} % {})", l.code.as_str(), r.code.as_str())),
                    Ty::I64,
                    None,
                ));
            }
            let t = if l.ty == Ty::F64 || r.ty == Ty::F64 {
                Ty::F64
            } else {
                Ty::I64
            };
            l = self.coerce(&l, &t)?;
            r = self.coerce(&r, &t)?;
            return Ok(Val::new(
                Code::Str(format!(
                    "({} {} {})",
                    l.code.as_str(),
                    op,
                    r.code.as_str()
                )),
                t,
                None,
            ));
        }
        Err(Refusal::new("4012", format!("bad binary op {}", op)))
    }
}
