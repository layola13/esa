//! Type descriptors (mirrors Python type tuples) and helpers:
//! sla_type, join_types, float_lit, Python-compatible float repr.
use crate::diag::Refusal;

/// A type descriptor. Mirrors Python: 'i64'/'f64'/'bool'/'atom' strings,
/// ('list', elem, size), ('bytes',), ('struct', name), ('res',),
/// ('tupleval', [...]), ('dual',), ('byteslice', None, off, len),
/// plus None (unknown) as Unknown.
#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    I64,
    F64,
    Bool,
    Atom,
    List(Box<Ty>, usize),
    /// Map trace type (key/value types and capacity). Lowered to the existing MapOut.
    Map(Box<Ty>, Box<Ty>, usize),
    Bytes,
    Struct(String),
    Res,
    TupleVal(Vec<Ty>),
    /// G38 (B1): a fixed-length heterogeneous list -- one type per
    /// position, in order. Created only when the element join fails
    /// but every element is an i64-width scalar (Atom/I64), so the
    /// runtime layout is a flat i64 array. A hetero list is never a
    /// tuple (it is a list: [a,1] /= {a,1}) and never a map entry.
    HeteroList(Vec<Ty>),
    Dual,
    /// G44: a three-form parameter (int | float | atom) joined
    /// from a Dual plus an int call site (see the trace arm in
    /// eval_call.rs). A Tri travels as the (istr_, i, f) triple,
    /// the same three slots as a Dual.
    Tri,
    /// G53 (D2): a container|scalar union parameter — the first
    /// component is the container side (List, TupleVal, or a MapOut
    /// struct after inference), the second the scalar (or other)
    /// side. Only the "container|scalar" shape is formed (see
    /// union_of in eval_call.rs); the parameter travels as (flag,
    /// container payload, i64 slot, f64 slot).
    Union(Box<Ty>, Box<Ty>),
    ByteSlice(usize, Option<usize>),
    Unknown,
}

/// Python repr(float): shortest round-trip, exponent with sign and at
/// least two digits (1e+16, 1.5e-07), 'inf'/'-inf'/'nan'.
pub fn py_repr_f64(v: f64) -> String {
    if v.is_nan() {
        return "nan".to_string();
    }
    if v.is_infinite() {
        return if v > 0.0 { "inf".to_string() } else { "-inf".to_string() };
    }
    let s = format!("{:?}", v);
    if let Some(pos) = s.find('e') {
        let (mant, exp) = s.split_at(pos);
        let exp_val: i32 = exp[1..].parse().unwrap_or(0);
        return format!("{}e{:+03}", mant, exp_val);
    }
    s
}

/// float_lit: repr(float(n)), appending ".0" when there is neither '.'
/// nor 'e' (mirrors Python float_lit).
pub fn float_lit(n: f64) -> String {
    let s = py_repr_f64(n);
    if s.contains('.') || s.contains('e') {
        s
    } else {
        format!("{}.0", s)
    }
}

pub fn sla_type(t: &Ty) -> Result<String, Refusal> {
    match t {
        Ty::I64 => Ok("i64".to_string()),
        Ty::F64 => Ok("f64".to_string()),
        Ty::Bool => Ok("bool".to_string()),
        Ty::Atom => Ok("i64".to_string()),
        Ty::List(et, n) => Ok(format!("[{}; {}]", sla_type(et)?, n)),
        Ty::HeteroList(ts) => {
            // A fixed hetero list of i64-width scalars renders as
            // a flat i64 array -- the runtime layout. Any other
            // position type cannot render as a flat array.
            if ts.iter().all(|t| matches!(t, Ty::Atom | Ty::I64)) {
                Ok(format!("[i64; {}]", ts.len()))
            } else {
                Err(Refusal::new("4012", format!("cannot render type {:?}", t)))
            }
        }
        Ty::Bytes => Ok("Bytes".to_string()),
        Ty::Struct(name) => Ok(name.clone()),
        Ty::Res => Ok("Res".to_string()),
        // G53 (D2): a Union parameter never renders as a single
        // type — sla_params declares its slots (like Dual/Tri).
        Ty::Union(..) => {
            Err(Refusal::new("4012", format!("cannot render type {:?}", t)))
        }
        _ => Err(Refusal::new("4012", format!("cannot render type {:?}", t))),
    }
}

/// join_types mirrors Python join_types (None is Unknown here).
pub fn join_types(a: &Ty, b: &Ty) -> Result<Ty, Refusal> {
    if *a == Ty::Unknown {
        return Ok(b.clone());
    }
    if *b == Ty::Unknown {
        return Ok(a.clone());
    }
    if a == b {
        return Ok(a.clone());
    }
    if matches!((a, b), (Ty::I64, Ty::F64) | (Ty::F64, Ty::I64)) {
        return Ok(Ty::F64);
    }
    if let (Ty::List(ea, na), Ty::List(eb, nb)) = (a, b) {
        let et = join_types(ea, eb)?;
        let n = if *na != 0 && *nb != 0 {
            (*na).max(*nb)
        } else if *na != 0 {
            *na
        } else {
            *nb
        };
        return Ok(Ty::List(Box::new(et), n));
    }
    if let (Ty::Map(ka, va, na), Ty::Map(kb, vb, nb)) = (a, b) {
        return Ok(Ty::Map(
            Box::new(join_types(ka, kb)?),
            Box::new(join_types(va, vb)?),
            (*na).max(*nb),
        ));
    }
    // G19 (Item 4): join tuple types element-wise (arity must agree).
    if let (Ty::TupleVal(ta), Ty::TupleVal(tb)) = (a, b) {
        if ta.len() != tb.len() {
            return Err(Refusal::new(
                "4011",
                format!("type conflict {:?} vs {:?}", a, b),
            ));
        }
        let mut ts = Vec::new();
        for (x, y) in ta.iter().zip(tb.iter()) {
            ts.push(join_types(x, y)?);
        }
        return Ok(Ty::TupleVal(ts));
    }
    // G38 (B1): join heterogeneous lists per position; arity
    // mismatch or an unjoinable position refuses 4011. A hetero
    // list never joins with a uniform list (different shapes).
    if let (Ty::HeteroList(ta), Ty::HeteroList(tb)) = (a, b) {
        if ta.len() != tb.len() {
            return Err(Refusal::new(
                "4011",
                format!("type conflict {:?} vs {:?}", a, b),
            ));
        }
        let mut ts = Vec::new();
        for (x, y) in ta.iter().zip(tb.iter()) {
            ts.push(join_types(x, y)?);
        }
        return Ok(Ty::HeteroList(ts));
    }
    Err(Refusal::new(
        "4011",
        format!("type conflict {:?} vs {:?}", a, b),
    ))
}
