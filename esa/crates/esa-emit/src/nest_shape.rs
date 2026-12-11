//! G32: true-length shapes of nested list literals (muse #32393).
//!
//! A nested comparison needs each inner list's *logical* length,
//! but a comparison site only sees `Code::Pair(arr, len)` for the
//! outer list. Neither the Ty's `n` (a joined capacity/max) nor
//! the physical array size (zero-padded by coerce) is the logical
//! length, so the shape is derived from one of two exact sources:
//!   * the static value (`Val.statik`), when the operand is a
//!     fully static literal -- exact at every depth (read
//!     alongside the type: a static Bin is `Bytes` to the
//!     evaluator but a char list to lowering, see
//!     `shape_from_value_ty`);
//!   * the literal code, when no padding can be hiding in it:
//!     the joined inner capacity must be 1 at every level, so
//!     every non-empty inner literal has true length exactly 1.
//! Anything else (mk/param/var direct forms, runtime-built
//! literals with unequal inner lengths) refuses 4012 loudly --
//! the general fix needs threading inner lengths through the
//! Pair representation, which is a later gate's work.
use esa_ast::{Code, Refusal, Ty, Val, Value};

use crate::coerce::{split_top_level, strip_array_literal};

/// The pre-G28 refusal for list comparisons, kept verbatim.
fn list_refusal() -> Refusal {
    Refusal::new(
        "4012",
        "equality comparison on lists not supported".to_string(),
    )
}

/// A nested list's true-length shape: `Scalar` for a non-list
/// element, `List` with the true length and one shape per element.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum NestShape {
    Scalar,
    List { len: usize, elems: Vec<NestShape> },
}

/// The static value's shape, read alongside its type. The two
/// agree except for a static Bin literal, which the evaluator
/// sees as `Bytes` but lowering renders as a char list
/// (`forms.rs`: `Ty::List(I64)`). The emitted code compares the
/// char-list form, so the shape follows the *type* there: a
/// `Bytes` value under a `List` type is a list of byte ints.
/// (A binary sits one nesting level deeper than the same bytes
/// as a char list, so a Bin can never be confused with a char
/// list at the same depth -- the mixed arm folds those false.)
fn shape_from_value_ty(v: &Value, ty: &Ty) -> NestShape {
    match ty {
        Ty::List(inner, _) => match v {
            Value::List(items) => NestShape::List {
                len: items.len(),
                elems: items
                    .iter()
                    .map(|it| shape_from_value_ty(it, inner))
                    .collect(),
            },
            Value::Bytes(bs) => NestShape::List {
                len: bs.len(),
                elems: vec![NestShape::Scalar; bs.len()],
            },
            _ => NestShape::Scalar,
        },
        _ => NestShape::Scalar,
    }
}

/// Derive the true-length shape of a nested-list operand. The
/// operand must be a direct array literal: a param/var/mk operand
/// has a path/temp code and refuses even if a static value happens
/// to be attached (muse #32393: those forms stay refused).
pub(crate) fn nest_shape(v: &Val) -> Result<NestShape, Refusal> {
    let (arr, len_s) = match &v.code {
        Code::Pair(a, ln) => (a.clone(), ln.clone()),
        _ => return Err(list_refusal()),
    };
    if strip_array_literal(&arr).is_none() {
        return Err(list_refusal());
    }
    let true_len: usize = len_s.parse().map_err(|_| list_refusal())?;
    if let Some(sv) = &v.statik {
        if let Value::List(items) = sv {
            if items.len() != true_len {
                return Err(list_refusal());
            }
            return Ok(shape_from_value_ty(sv, &v.ty));
        }
    }
    shape_from_code(&arr, true_len, &v.ty)
}

/// Parse the true-length shape from literal code. Exact only
/// when the joined capacity is 1 at every List level (see the
/// module docs); a larger capacity may hide zero padding, so
/// refuse rather than guess. Only the first `true_len` top-level
/// elements count -- the rest is dead D2 padding.
fn shape_from_code(code: &str, true_len: usize, ty: &Ty) -> Result<NestShape, Refusal> {
    let (elem_ty, n_cap) = match ty {
        Ty::List(e, n) => ((**e).clone(), *n),
        _ => return Err(list_refusal()),
    };
    if n_cap != 1 {
        return Err(list_refusal());
    }
    let inner = strip_array_literal(code).ok_or_else(list_refusal)?;
    // muse 48588: repeat-form literal `[z; n]` — every element is
    // the same code; shape it as true_len copies of that element.
    if let Some((elem, _count)) = crate::coerce::parse_repeat_literal(inner) {
        let parts = vec![elem; true_len];
        return shape_from_parts(&parts, true_len, &elem_ty);
    }
    let parts = split_top_level(inner);
    shape_from_parts(&parts, true_len, &elem_ty)
}

fn shape_from_parts(
    parts: &[String],
    true_len: usize,
    elem_ty: &Ty,
) -> Result<NestShape, Refusal> {
    if parts.len() < true_len {
        return Err(list_refusal());
    }
    let mut elems = Vec::new();
    for p in parts.iter().take(true_len) {
        let p = p.trim();
        match elem_ty {
            Ty::List(_, _) => {
                if !p.starts_with('[') {
                    return Err(list_refusal());
                }
                elems.push(shape_from_code(p, 1, elem_ty)?);
            }
            _ => elems.push(NestShape::Scalar),
        }
    }
    Ok(NestShape::List {
        len: true_len,
        elems,
    })
}
