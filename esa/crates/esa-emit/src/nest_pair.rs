//! G34: Pair-representation threading of nested-list inner lengths
//! (muse #33162, PLAN-gate34.md).
//!
//! A nested comparison needs each inner list's *logical* length, but
//! a comparison site only sees `Code::Pair(arr, len)` for the outer
//! list. G32/G33 derived the shape statically (literals only). G34
//! threads the true inner lengths through the Pair representation so
//! direct forms (mk returns, parameters, forwarded vars) compare:
//!   * literals record their shape at construction (lower_list);
//!   * a nested-list parameter travels with extra `<nm>_lens`
//!     arguments, one array per inner level (see `lens_param_tys`);
//!   * a function returning a nested list carries the lengths in
//!     its out-struct `lens` field(s) (see outlayout / stmt);
//!   * the comparison consumes `Val.shape` with a runtime loop
//!     (`emit_nest_rt`): inner length comparisons and subscript
//!     guards are all runtime code, never a static unrolling.
//! The length iron rule holds throughout: a shape is recorded only
//! when every inner length is exact; anything unthreaded refuses
//! 4012 loudly at the comparison site (never zero, never a guess,
//! never the Ty `n` or a physical array size).
use crate::{Translator, Writer};
use esa_ast::{Code, Refusal, RuntimeShape, Ty, Val};

/// The pre-G28 refusal for list comparisons, kept verbatim.
fn rt_refusal() -> Refusal {
    Refusal::new(
        "4012",
        "equality comparison on lists not supported".to_string(),
    )
}

/// True when `ty` is a nested list (a list whose elements are lists).
pub(crate) fn is_nested_list(ty: &Ty) -> bool {
    matches!(ty, Ty::List(inner, _) if matches!(&**inner, Ty::List(..)))
}

/// True when `ty` is a list value: a uniform list or a fixed-length
/// heterogeneous list (G38 B1). Both travel as a flat i64 array.
pub(crate) fn is_listish(ty: &Ty) -> bool {
    matches!(ty, Ty::List(..) | Ty::HeteroList(_))
}

/// Name of the lens parameter/field holding the level-`level`
/// inner lengths of a nested list named `nm`. Level 1 is `<nm>_lens`,
/// deeper levels `<nm>_lens2`, `<nm>_lens3`, ...
pub(crate) fn lens_param_name(nm: &str, level: usize) -> String {
    if level <= 1 {
        format!("{}_lens", nm)
    } else {
        format!("{}_lens{}", nm, level)
    }
}

/// The type of the level-`level` lens array for a value of type
/// `ty`: a `level`-deep nested array with dimensions `[n1, n2, ...,
/// n_level]` (the capacities from the outside in) and `i64` leaves.
/// `None` when `ty` has fewer than `level + 1` list levels.
pub(crate) fn lens_array_ty(ty: &Ty, level: usize) -> Option<Ty> {
    let mut caps: Vec<usize> = Vec::new();
    let mut cur: &Ty = ty;
    while let Ty::List(inner, n) = cur {
        caps.push(*n);
        cur = &**inner;
    }
    if caps.len() < 2 || level < 1 || level >= caps.len() {
        return None;
    }
    let mut lt = Ty::I64;
    for k in (0..level).rev() {
        lt = Ty::List(Box::new(lt), caps[k]);
    }
    Some(lt)
}

/// The lens parameters for a nested-list type, one `(name, Ty)` per
/// inner level (see `lens_array_ty`). Empty for a non-nested type.
pub(crate) fn lens_param_tys(nm: &str, ty: &Ty) -> Vec<(String, Ty)> {
    let mut out = Vec::new();
    let mut level = 1;
    while let Some(lt) = lens_array_ty(ty, level) {
        out.push((lens_param_name(nm, level), lt));
        level += 1;
    }
    out
}

/// The lens array expression at nesting `level` (1-based) of a
/// runtime shape, or `None` when this level has no lens array
/// (scalar elements at this level).
pub(crate) fn shape_lens_at(shape: &RuntimeShape, level: usize) -> Option<String> {
    let mut cur = shape;
    for _ in 1..level {
        cur = match cur {
            RuntimeShape::List { elem, .. } => elem,
            _ => return None,
        };
    }
    match cur {
        RuntimeShape::List { lens, .. } => lens.clone(),
        _ => None,
    }
}

/// Field name for the level-`level` lens array in a list-return
/// out-struct: `lens`, `lens2`, `lens3`, ...
pub(crate) fn lens_field_name(level: usize) -> String {
    if level <= 1 {
        "lens".to_string()
    } else {
        format!("lens{}", level)
    }
}

/// The lens fields for a list-return out-struct, one `(name, Ty)`
/// per inner level. Empty for a non-nested return type.
pub(crate) fn lens_field_tys(ty: &Ty) -> Vec<(String, Ty)> {
    let mut out = Vec::new();
    let mut level = 1;
    while let Some(lt) = lens_array_ty(ty, level) {
        out.push((lens_field_name(level), lt));
        level += 1;
    }
    out
}

/// A shape built from a type alone (used for empty literals, whose
/// elements have no values to read). Lengths are unknown, so every
/// list node has `lens: None`; only the structure comes from the type.
pub(crate) fn shape_of_ty(ty: &Ty) -> RuntimeShape {
    match ty {
        Ty::List(inner, _) => RuntimeShape::List {
            elem: Box::new(shape_of_ty(inner)),
            lens: None,
        },
        // G38 (B1): a hetero list is a flat list of scalars (its
        // fixed length lives in the type, not in a lens array).
        Ty::HeteroList(_) => RuntimeShape::List {
            elem: Box::new(RuntimeShape::Scalar),
            lens: None,
        },
        _ => RuntimeShape::Scalar,
    }
}

/// Replace the `lens` of a list shape node (the representative's
/// lens is rebuilt from the elements' own lens arrays; see
/// `literal_shape`).
fn with_lens(shape: &RuntimeShape, lens: Option<String>) -> RuntimeShape {
    match shape {
        RuntimeShape::Scalar => RuntimeShape::Scalar,
        RuntimeShape::List { elem, .. } => RuntimeShape::List {
            elem: elem.clone(),
            lens,
        },
    }
}

/// The runtime shape of a list literal built from its lowered
/// element values and the joined element type. Returns `None` when
/// the shape cannot be established exactly (mixed list/scalar
/// elements, or a nested element without a threaded shape): the
/// caller then records no shape and the comparison refuses 4012
/// unless the static arm derives it. The lens arrays use the true
/// lengths (element Pair len codes), never D2 padding or Ty `n`.
pub(crate) fn literal_shape(elems: &[Val], et: &Ty) -> Option<RuntimeShape> {
    if elems.is_empty() {
        return Some(RuntimeShape::List {
            elem: Box::new(shape_of_ty(et)),
            lens: None,
        });
    }
    // All elements must share one kind (list or scalar); a mix has
    // no single representative element shape. A hetero list is a
    // list element (G38 B1).
    let is_list_ty = |t: &Ty| matches!(t, Ty::List(..) | Ty::HeteroList(_));
    let all_list = elems.iter().all(|e| is_list_ty(&e.ty));
    let all_scalar = elems.iter().all(|e| !is_list_ty(&e.ty));
    if !all_list && !all_scalar {
        return None;
    }
    if all_scalar {
        return Some(RuntimeShape::List {
            elem: Box::new(RuntimeShape::Scalar),
            lens: None,
        });
    }
    // All elements are lists: the lens array is the elements' true
    // lengths; the representative element is the first element's
    // shape with its lens rebuilt as the nested array of every
    // element's own lens array (or None when the elements are
    // lists of scalars).
    let mut lens_parts: Vec<String> = Vec::new();
    let mut elem_lens: Vec<Option<String>> = Vec::new();
    let mut rep: Option<RuntimeShape> = None;
    for e in elems {
        let len = match &e.code {
            Code::Pair(_, l) => l.clone(),
            _ => return None,
        };
        lens_parts.push(len);
        // A flat-list element carries no threaded shape (it has no
        // inner lengths); derive it from its type. A nested-list
        // element without a shape cannot be measured, so refuse.
        let es = match e.shape.clone() {
            Some(s) => s,
            None => match &e.ty {
                Ty::List(inner, _) if !matches!(&**inner, Ty::List(..)) => {
                    shape_of_ty(&e.ty)
                }
                Ty::HeteroList(_) => shape_of_ty(&e.ty),
                _ => return None,
            },
        };
        if !matches!(es, RuntimeShape::List { .. }) {
            return None;
        }
        if rep.is_none() {
            rep = Some(es.clone());
        }
        elem_lens.push(match &es {
            RuntimeShape::List { lens, .. } => lens.clone(),
            RuntimeShape::Scalar => None,
        });
    }
    let rep = rep?;
    // The representative's lens is the nested array of the
    // elements' lens arrays; None when the elements are lists of
    // scalars (their lens is None).
    let rep_lens = if elem_lens.iter().all(|l| l.is_none()) {
        None
    } else {
        let mut parts: Vec<String> = Vec::new();
        for l in &elem_lens {
            parts.push(l.clone()?);
        }
        Some(format!("[{}]", parts.join(", ")))
    };
    Some(RuntimeShape::List {
        elem: Box::new(with_lens(&rep, rep_lens)),
        lens: Some(format!("[{}]", lens_parts.join(", "))),
    })
}

/// The shape of a nested-list parameter named `nm` of type `ty`,
/// built from its `<nm>_lens` arguments (see `lens_param_tys`).
/// A flat list parameter has no lens array (`lens: None`).
pub(crate) fn param_shape(nm: &str, ty: &Ty) -> RuntimeShape {
    param_shape_level(nm, ty, 1)
}

fn param_shape_level(nm: &str, ty: &Ty, level: usize) -> RuntimeShape {
    match ty {
        Ty::List(inner, _) => {
            let is_list_elem = matches!(&**inner, Ty::List(..));
            let elem = if is_list_elem {
                Box::new(param_shape_level(nm, inner, level + 1))
            } else {
                Box::new(RuntimeShape::Scalar)
            };
            let lens = if is_list_elem {
                Some(lens_param_name(nm, level))
            } else {
                None
            };
            RuntimeShape::List { elem, lens }
        }
        _ => RuntimeShape::Scalar,
    }
}

/// The shape of a nested-list value held in a list-return
/// out-struct spilled to `tmp`: the inner lengths live in the
/// `{tmp}.lens` fields. A flat list has no lens field (`lens: None`).
pub(crate) fn out_shape(tmp: &str, ty: &Ty) -> RuntimeShape {
    out_shape_level(tmp, ty, 1)
}

fn out_shape_level(tmp: &str, ty: &Ty, level: usize) -> RuntimeShape {
    match ty {
        Ty::List(inner, _) => {
            let is_list_elem = matches!(&**inner, Ty::List(..));
            let elem = if is_list_elem {
                Box::new(out_shape_level(tmp, inner, level + 1))
            } else {
                Box::new(RuntimeShape::Scalar)
            };
            let lens = if is_list_elem {
                Some(format!("{}.{}", tmp, lens_field_name(level)))
            } else {
                None
            };
            RuntimeShape::List { elem, lens }
        }
        _ => RuntimeShape::Scalar,
    }
}

/// Render `n` copies of an element zero as an sla array literal.
/// muse 48588 (esa gen scale): the repeat form `[z; n]` keeps the
/// sla frontend from expanding every element into load/store/
/// release instructions (a 2000-element enumerated zero literal
/// alone blew the fn-size guard: x_strcat sla__build 18237).
/// Probe-verified repeat forms: scalar, nested array, bool, f64
/// and scalar-field struct elements all check/build/run with
/// independent slots. The one unsafe element is `bytes_new()`:
/// enumerated form calls it per slot (fresh Bytes each), repeat
/// form would evaluate once and alias, so any zero containing it
/// stays enumerated.
pub(crate) fn repeat_array(zero: &str, n: usize) -> String {
    if zero.contains("bytes_new()") {
        format!("[{}]", vec![zero; n].join(", "))
    } else {
        format!("[{}; {}]", zero, n)
    }
}

/// A zero literal for an array type (fresh lens arrays, listrec
/// zero accumulators). Scalars are `0` (`0.0` for f64, `false`
/// for bool, `bytes_new()` for Bytes); a list is the repeat form
/// of its element zero (see repeat_array).
pub(crate) fn zero_array(ty: &Ty) -> String {
    match ty {
        Ty::List(inner, n) => {
            let z = zero_array(inner);
            repeat_array(&z, *n)
        }
        // G38 (B1): a hetero list zeroes per position (one zero
        // per element type, in order).
        Ty::HeteroList(tys) => {
            let zs: Vec<String> = tys.iter().map(zero_array).collect();
            format!("[{}]", zs.join(", "))
        }
        Ty::F64 => "0.0".to_string(),
        Ty::Bool => "false".to_string(),
        Ty::Bytes => "bytes_new()".to_string(),
        _ => "0".to_string(),
    }
}

impl Translator {
    /// Materialise every lens array in a runtime shape into a
    /// simple name (a variable or field access) before a comparison
    /// loop indexes it. A literal (nested) array would otherwise be
    /// indexed as a literal, which the emitter must not do;
    /// parameters and out-struct fields are already simple and pass
    /// through. Returns the resolved shape; the temps are emitted
    /// into `w` ahead of the comparison.
    pub(crate) fn resolve_shape(
        &mut self,
        shape: &RuntimeShape,
        w: &mut Writer,
    ) -> RuntimeShape {
        match shape {
            RuntimeShape::Scalar => RuntimeShape::Scalar,
            RuntimeShape::List { elem, lens } => {
                let lens = lens.as_ref().map(|e| self.materialize(e, w));
                RuntimeShape::List {
                    elem: Box::new(self.resolve_shape(elem, w)),
                    lens,
                }
            }
        }
    }

    /// Copy a lens array `src` (of array type `src_ty`) into the
    /// existing array variable `dst` (of array type `dst_ty`),
    /// element-wise over the overlapping capacity. Dead slots (past
    /// the true length) are zero in the source and stay zero in the
    /// destination, so copying the full overlapping capacity is
    /// exact. Nested arrays recurse per element.
    fn copy_lens_into(
        &mut self,
        src: &str,
        src_ty: &Ty,
        dst_ty: &Ty,
        dst: &str,
        w: &mut Writer,
    ) {
        let (src_elem, src_n) = match src_ty {
            Ty::List(e, n) => ((**e).clone(), *n),
            _ => return,
        };
        let (dst_elem, dst_n) = match dst_ty {
            Ty::List(e, n) => ((**e).clone(), *n),
            _ => return,
        };
        let n = src_n.min(dst_n);
        if n == 0 {
            return;
        }
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, n));
        let src_i = format!("{}[{}]", src, idx);
        let dst_i = format!("{}[{}]", dst, idx);
        if matches!(src_elem, Ty::List(..)) && matches!(dst_elem, Ty::List(..)) {
            let inner = self.rebuild_lens_array(&src_i, &src_elem, &dst_elem, w);
            w.w(&format!("{} = {};", dst_i, inner));
        } else {
            w.w(&format!("{} = {};", dst_i, src_i));
        }
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
    }

    /// An expression for a `dst_ty`-sized lens array holding the
    /// source's lengths. When the types already match, the source
    /// is passed through (call-site arguments travel by value);
    /// otherwise it is rebuilt into a fresh zero-padded temp.
    pub(crate) fn rebuild_lens_array(
        &mut self,
        src: &str,
        src_ty: &Ty,
        dst_ty: &Ty,
        w: &mut Writer,
    ) -> String {
        if src_ty == dst_ty {
            return src.to_string();
        }
        let src = self.materialize(src, w);
        let tmp = self.tmp();
        w.w(&format!("let {} = {};", tmp, zero_array(dst_ty)));
        self.copy_lens_into(&src, src_ty, dst_ty, &tmp, w);
        tmp
    }

    /// Copy a lens array into a fresh array of `dst_ty` (the return
    /// site: the out-struct must own its lens array, never alias
    /// another call's out-struct field). Always copies, even when
    /// the types match.
    pub(crate) fn copy_lens_array(
        &mut self,
        src: &str,
        src_ty: &Ty,
        dst_ty: &Ty,
        w: &mut Writer,
    ) -> String {
        let src = self.materialize(src, w);
        let tmp = self.tmp();
        w.w(&format!("let {} = {};", tmp, zero_array(dst_ty)));
        self.copy_lens_into(&src, src_ty, dst_ty, &tmp, w);
        tmp
    }

    /// Push the lens arguments for a nested-list parameter after
    /// its pair (arr, len) have been pushed: one `<nm>_lens` array
    /// per inner level, rebuilt to the parameter's capacity. A
    /// missing threaded shape refuses loudly (4012) rather than
    /// emitting a call with a missing argument.
    pub(crate) fn push_lens_args(
        &mut self,
        want: &Ty,
        v: &Val,
        sla_args: &mut Vec<String>,
        w: &mut Writer,
    ) -> Result<(), Refusal> {
        let shape = v.shape.clone().ok_or_else(|| {
            Refusal::new(
                "4012",
                "nested list argument without threaded inner lengths".to_string(),
            )
        })?;
        let mut level = 1;
        while let Some(dst_ty) = lens_array_ty(want, level) {
            let src_ty = lens_array_ty(&v.ty, level).ok_or_else(|| {
                Refusal::new(
                    "4012",
                    "nested list argument without threaded inner lengths".to_string(),
                )
            })?;
            let src = shape_lens_at(&shape, level).ok_or_else(|| {
                Refusal::new(
                    "4012",
                    "nested list argument without threaded inner lengths".to_string(),
                )
            })?;
            let arg = self.rebuild_lens_array(&src, &src_ty, &dst_ty, w);
            sla_args.push(arg);
            level += 1;
        }
        Ok(())
    }

    /// G34: emit the runtime comparison of two nested lists whose
    /// shapes (`sl`, `sr`) carry the true inner lengths. `res`
    /// holds equality-so-far. `ll`/`lr` are this level's length
    /// codes; `lens_l`/`lens_r` are the arrays holding this
    /// level's elements' lengths (`None` when the elements are
    /// scalars). Inner length comparisons and subscript guards are
    /// all runtime code: scalar elements compare in a `while res
    /// && i < ll` loop (the flat-path form), list elements recurse
    /// per runtime index with `lens[i]` as the inner length. No
    /// static unrolling anywhere in this arm.
    pub(crate) fn emit_nest_rt(
        &mut self,
        exact: bool,
        lc: &str,
        rc: &str,
        ll: &str,
        lr: &str,
        lens_l: Option<&str>,
        lens_r: Option<&str>,
        le: &Ty,
        re: &Ty,
        sl: &RuntimeShape,
        sr: &RuntimeShape,
        res: &str,
        w: &mut Writer,
    ) -> Result<(), Refusal> {
        // Exact equality folds provably unequal element types
        // (number vs atom, I64 vs F64) at every level.
        if exact {
            let num_atom = (matches!(le, Ty::I64 | Ty::F64) && re == &Ty::Atom)
                || (le == &Ty::Atom && matches!(re, Ty::I64 | Ty::F64));
            let num_mixed = matches!(le, Ty::I64 | Ty::F64)
                && matches!(re, Ty::I64 | Ty::F64)
                && le != re;
            if num_atom || num_mixed {
                w.w(&format!("{} = false;", res));
                return Ok(());
            }
        }
        w.open(&format!("if ({})", res));
        w.w(&format!("{} = ({} == {});", res, ll, lr));
        w.close();
        let (sl_elem, sr_elem) = match (sl, sr) {
            (
                RuntimeShape::List { elem: a, .. },
                RuntimeShape::List { elem: b, .. },
            ) => (a.as_ref(), b.as_ref()),
            _ => return Err(rt_refusal()),
        };
        match (sl_elem, sr_elem) {
            (RuntimeShape::Scalar, RuntimeShape::Scalar) => {
                let idx = self.tmp();
                w.w(&format!("let {} = 0;", idx));
                w.open(&format!("while {} && {} < {}", res, idx, ll));
                // G38 (B1): a hetero element pair compares per
                // position (or folds false against a uniform list).
                if matches!(le, Ty::HeteroList(_)) || matches!(re, Ty::HeteroList(_)) {
                    self.emit_hetero_cmp(
                        exact,
                        &format!("{}[{}]", lc, idx),
                        &format!("{}[{}]", rc, idx),
                        le,
                        re,
                        res,
                        w,
                    )?;
                } else {
                    let cmp = if exact {
                        self.list_elem_exact(
                            le,
                            re,
                            &format!("{}[{}]", lc, idx),
                            &format!("{}[{}]", rc, idx),
                        )?
                    } else {
                        self.list_elem_cmp(
                            le,
                            re,
                            &format!("{}[{}]", lc, idx),
                            &format!("{}[{}]", rc, idx),
                        )?
                    };
                    w.w(&format!("{} = {};", res, cmp));
                }
                w.w(&format!("{} = {} + 1;", idx, idx));
                w.close_nosemi();
                Ok(())
            }
            (RuntimeShape::List { .. }, RuntimeShape::List { .. }) => {
                // G38 (B1): a hetero element is a fixed-length
                // array with no lens field -- loop over the outer
                // length and compare each inner array per position.
                if matches!(le, Ty::HeteroList(_)) || matches!(re, Ty::HeteroList(_)) {
                    let idx = self.tmp();
                    w.w(&format!("let {} = 0;", idx));
                    w.open(&format!("while {} && {} < {}", res, idx, ll));
                    self.emit_hetero_cmp(
                        exact,
                        &format!("{}[{}]", lc, idx),
                        &format!("{}[{}]", rc, idx),
                        le,
                        re,
                        res,
                        w,
                    )?;
                    w.w(&format!("{} = {} + 1;", idx, idx));
                    w.close_nosemi();
                    return Ok(());
                }
                let (ile, ire) = match (le, re) {
                    (Ty::List(a, _), Ty::List(b, _)) => ((**a).clone(), (**b).clone()),
                    _ => return Err(rt_refusal()),
                };
                let lens_l = lens_l.ok_or_else(rt_refusal)?;
                let lens_r = lens_r.ok_or_else(rt_refusal)?;
                let (clens_l, clens_r) = match (sl_elem, sr_elem) {
                    (
                        RuntimeShape::List { lens: a, .. },
                        RuntimeShape::List { lens: b, .. },
                    ) => (a.clone(), b.clone()),
                    _ => unreachable!(),
                };
                let idx = self.tmp();
                w.w(&format!("let {} = 0;", idx));
                w.open(&format!("while {} && {} < {}", res, idx, ll));
                let lci = format!("{}[{}]", lc, idx);
                let rci = format!("{}[{}]", rc, idx);
                let ill = format!("{}[{}]", lens_l, idx);
                let ilr = format!("{}[{}]", lens_r, idx);
                let nlens_l = clens_l.map(|base| format!("{}[{}]", base, idx));
                let nlens_r = clens_r.map(|base| format!("{}[{}]", base, idx));
                self.emit_nest_rt(
                    exact,
                    &lci,
                    &rci,
                    &ill,
                    &ilr,
                    nlens_l.as_deref(),
                    nlens_r.as_deref(),
                    &ile,
                    &ire,
                    sl_elem,
                    sr_elem,
                    res,
                    w,
                )?;
                w.w(&format!("{} = {} + 1;", idx, idx));
                w.close_nosemi();
                Ok(())
            }
            // List against a non-list element: never equal.
            // A constant assignment indexes nothing, so no guard.
            _ => {
                w.w(&format!("{} = false;", res));
                Ok(())
            }
        }
    }
}
