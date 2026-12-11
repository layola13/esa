//! Runtime values of the constant evaluator (mirrors Python values:
//! int, float, ('atom', name), ('tuple', [v]), list, map, bytes,
//! ('fun', params, body, env)). True/false are Atom values.
use crate::diag::Refusal;
use crate::ty::{join_types, Ty};
use crate::ast::Node;
use std::collections::HashMap;

pub type Env = HashMap<String, Value>;

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Int(i64),
    Float(f64),
    Atom(String),
    Tuple(Vec<Value>),
    List(Vec<Value>),
    /// Ordered, unique {key, value} pairs from a map constructor.
    /// Ordinary lists of pairs still have the List tag.
    Map(Vec<Value>),
    Bytes(Vec<u8>),
    Fun(Vec<Node>, Vec<Node>, Env),
}

pub fn is_true(v: &Value) -> bool {
    matches!(v, Value::Atom(s) if s == "true")
}

pub fn atom(name: &str) -> Value {
    Value::Atom(name.to_string())
}

/// ev_num: numbers pass through, anything else is a refusal.
pub fn ev_num(v: &Value) -> Result<Value, Refusal> {
    match v {
        Value::Int(_) | Value::Float(_) => Ok(v.clone()),
        _ => Err(Refusal::new("4012", "not a number in constant evaluation".to_string())),
    }
}

pub fn as_f64(v: &Value) -> f64 {
    match v {
        Value::Int(i) => *i as f64,
        Value::Float(f) => *f,
        _ => 0.0,
    }
}

/// int(v): Python int() truncates toward zero.
pub fn as_i64(v: &Value) -> i64 {
    match v {
        Value::Int(i) => *i,
        Value::Float(f) => *f as i64,
        _ => 0,
    }
}

/// ev_eq mirrors Python ev_eq (Erlang == semantics).
pub fn ev_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Float(x), Value::Float(y)) => x == y,
        (Value::Int(x), Value::Float(y)) => (*x as f64) == *y,
        (Value::Float(x), Value::Int(y)) => *x == (*y as f64),
        (Value::Atom(x), Value::Atom(y)) => x == y,
        (Value::Tuple(x), Value::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| ev_eq(u, v))
        }
        (Value::List(x), Value::List(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| ev_eq(u, v))
        }
        (Value::Map(x), Value::Map(y)) => map_eq(x, y, ev_eq),
        (Value::Bytes(x), Value::Bytes(y)) => x == y,
        _ => false,
    }
}

/// ev_exact mirrors Erlang =:= semantics (exact equality): numbers
/// never coerce, so 1 =:= 1.0 is false; lists/tuples compare
/// element-wise exactly. (G30: the old discriminant-only check in
/// eval.rs let [1] =:= [1.0] pass as true.)
pub fn ev_exact(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Float(x), Value::Float(y)) => x.to_bits() == y.to_bits(),
        (Value::Atom(x), Value::Atom(y)) => x == y,
        (Value::Tuple(x), Value::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| ev_exact(u, v))
        }
        (Value::List(x), Value::List(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| ev_exact(u, v))
        }
        (Value::Map(x), Value::Map(y)) => map_eq(x, y, ev_exact),
        (Value::Bytes(x), Value::Bytes(y)) => x == y,
        _ => false,
    }
}

fn map_eq(x: &[Value], y: &[Value], value_eq: fn(&Value, &Value) -> bool) -> bool {
    x.len() == y.len() && x.iter().zip(y).all(|(a, b)| {
        match (a, b) {
            (Value::Tuple(a), Value::Tuple(b)) if a.len() == 2 && b.len() == 2 => {
                ev_exact(&a[0], &b[0]) && value_eq(&a[1], &b[1])
            }
            _ => false,
        }
    })
}

/// type_of_value mirrors Python type_of_value.
pub fn type_of_value(v: &Value) -> Result<Ty, Refusal> {
    match v {
        Value::Int(_) => Ok(Ty::I64),
        Value::Float(_) => Ok(Ty::F64),
        Value::Atom(_) => Ok(Ty::Atom),
        Value::List(items) => {
            if items.is_empty() {
                return Ok(Ty::List(Box::new(Ty::I64), 0));
            }
            let mut tys = Vec::new();
            for x in items {
                tys.push(type_of_value(x)?);
            }
            let mut et = tys[0].clone();
            for t in &tys[1..] {
                match join_types(&et, t) {
                    Ok(j) => et = j,
                    Err(e) => {
                        // G38 (B1): a fixed-length heterogeneous
                        // list of i64-width scalars keeps its
                        // per-position types instead of failing the
                        // trace -- the flat i64 array renders, and
                        // the comparison walks it per position.
                        // Anything else still fails (the trace
                        // skips the return, keeping the loud 4012).
                        if tys.iter().all(|t| matches!(t, Ty::Atom | Ty::I64)) {
                            return Ok(Ty::HeteroList(tys));
                        }
                        return Err(e);
                    }
                }
            }
            Ok(Ty::List(Box::new(et), items.len()))
        }
        Value::Map(items) => {
            let mut key = Ty::Unknown;
            let mut val = Ty::Unknown;
            for item in items {
                let Value::Tuple(pair) = item else {
                    return Err(Refusal::new("4012", "invalid map entry".to_string()));
                };
                if pair.len() != 2 {
                    return Err(Refusal::new("4012", "invalid map pair arity".to_string()));
                }
                key = join_types(&key, &type_of_value(&pair[0])?)?;
                val = join_types(&val, &type_of_value(&pair[1])?)?;
            }
            Ok(Ty::Map(Box::new(key), Box::new(val), items.len()))
        }
        Value::Tuple(items) => {
            let mut ts = Vec::new();
            for x in items {
                ts.push(type_of_value(x)?);
            }
            Ok(Ty::TupleVal(ts))
        }
        Value::Bytes(_) => Ok(Ty::Bytes),
        Value::Fun(_, _, _) => Err(Refusal::new(
            "4012",
            format!("cannot type value {:?}", v),
        )),
    }
}

/// render_erlang mirrors Python render_erlang (~p rendering).
pub fn render_erlang(v: &Value) -> Result<String, Refusal> {
    match v {
        Value::Int(i) => Ok(i.to_string()),
        Value::Float(f) => Ok(crate::ty::py_repr_f64(*f)),
        Value::Atom(name) => Ok(name.clone()),
        Value::Tuple(items) => {
            let parts: Result<Vec<String>, Refusal> =
                items.iter().map(render_erlang).collect();
            Ok(format!("{{{}}}", parts?.join(",")))
        }
        Value::List(items) => {
            if !items.is_empty()
                && items
                    .iter()
                    .all(|x| matches!(x, Value::Int(i) if (32..=126).contains(i)))
            {
                let mut s: String = items
                    .iter()
                    .map(|x| match x {
                        Value::Int(i) => (*i as u8) as char,
                        _ => '?',
                    })
                    .collect();
                s = s.replace('\\', "\\\\").replace('"', "\\\"");
                return Ok(format!("\"{}\"", s));
            }
            let parts: Result<Vec<String>, Refusal> =
                items.iter().map(render_erlang).collect();
            Ok(format!("[{}]", parts?.join(",")))
        }
        Value::Map(items) => {
            let parts: Result<Vec<_>, Refusal> = items.iter().map(|it| match it {
                Value::Tuple(pair) if pair.len() == 2 => {
                    Ok(format!("{} => {}", render_erlang(&pair[0])?, render_erlang(&pair[1])?))
                }
                _ => Err(Refusal::new("4012", "invalid map pair".to_string())),
            }).collect();
            Ok(format!("#{{{}}}", parts?.join(",")))
        }
        Value::Bytes(bytes) => {
            if let Ok(s) = std::str::from_utf8(bytes) {
                if s.chars().all(|c| (32..=126).contains(&(c as u32))) {
                    return Ok(format!("<<\"{}\">>", s));
                }
            }
            let parts: Vec<String> = bytes.iter().map(|b| b.to_string()).collect();
            Ok(format!("<<{}>>", parts.join(",")))
        }
        Value::Fun(_, _, _) => Err(Refusal::new(
            "4012",
            format!("cannot render value {:?}", v),
        )),
    }
}
