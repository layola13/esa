//! `maps:*` remote-call evaluation (G13 K2, muse #26801 ruling A):
//! a map is a `Value::Map` of `Value::Tuple([k, v])` pairs, sorted
//! by Erlang term order and deduplicated (the later value wins for a
//! repeated key). Float keys are refused — the ruling forbids
//! inventing float-key semantics.
use crate::eval::{refusal, EvalResult, Evaluator};
use esa_ast::Value;
use std::cmp::Ordering;

/// Erlang term order over the value shapes a map can carry:
/// number < atom < tuple < map < list < bitstring (reference / fun /
/// port / pid have no `Value` form here, so funs sort last). Numbers
/// sort numerically (int/float mixed by value), atoms by name,
/// tuples first by size then element-wise, lists element-wise with a
/// shorter prefix first, binaries byte-wise.
pub fn term_cmp(a: &Value, b: &Value) -> Ordering {
    let rank = |v: &Value| match v {
        Value::Int(_) | Value::Float(_) => 0,
        Value::Atom(_) => 1,
        Value::Tuple(_) => 2,
        Value::Map(_) => 3,
        Value::List(_) => 4,
        Value::Bytes(_) => 5,
        Value::Fun(..) => 6,
    };
    let (ra, rb) = (rank(a), rank(b));
    if ra != rb {
        return ra.cmp(&rb);
    }
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::Float(x), Value::Float(y)) => {
            x.partial_cmp(y).unwrap_or(Ordering::Equal)
        }
        (Value::Int(x), Value::Float(y)) => {
            (*x as f64).partial_cmp(y).unwrap_or(Ordering::Equal)
        }
        (Value::Float(x), Value::Int(y)) => {
            x.partial_cmp(&(*y as f64)).unwrap_or(Ordering::Equal)
        }
        (Value::Atom(x), Value::Atom(y)) => x.cmp(y),
        (Value::Tuple(xs), Value::Tuple(ys)) => seq_cmp(xs, ys),
        (Value::Map(xs), Value::Map(ys)) => map_cmp(xs, ys),
        // G29: lists order lexicographically (element-wise, first
        // difference decides; shorter prefix first) — NOT size-first
        // like tuples. seq_cmp's size-first rule is correct only for
        // tuples; applying it to lists misordered e.g. [2] vs [1, 9].
        (Value::List(xs), Value::List(ys)) => list_cmp(xs, ys),
        (Value::Bytes(xs), Value::Bytes(ys)) => xs.cmp(ys),
        _ => Ordering::Equal,
    }
}

/// Map term order: size, ordered keys, then corresponding values.
fn map_cmp(xs: &[Value], ys: &[Value]) -> Ordering {
    let n = xs.len().cmp(&ys.len());
    if n != Ordering::Equal {
        return n;
    }
    for slot in [0, 1] {
        for (x, y) in xs.iter().zip(ys) {
            if let (Value::Tuple(x), Value::Tuple(y)) = (x, y) {
                if let (Some(x), Some(y)) = (x.get(slot), y.get(slot)) {
                    let order = term_cmp(x, y);
                    if order != Ordering::Equal {
                        return order;
                    }
                }
            }
        }
    }
    Ordering::Equal
}

/// Sequence order (tuples): shorter first, then element-wise by
/// term order.
fn seq_cmp(xs: &[Value], ys: &[Value]) -> Ordering {
    match xs.len().cmp(&ys.len()) {
        Ordering::Equal => {
            for (x, y) in xs.iter().zip(ys.iter()) {
                let c = term_cmp(x, y);
                if c != Ordering::Equal {
                    return c;
                }
            }
            Ordering::Equal
        }
        c => c,
    }
}

/// List order (Erlang): element-wise by term order; the first
/// differing element decides; if all elements agree up to the
/// shorter length, the shorter list is smaller.
fn list_cmp(xs: &[Value], ys: &[Value]) -> Ordering {
    for (x, y) in xs.iter().zip(ys.iter()) {
        let c = term_cmp(x, y);
        if c != Ordering::Equal {
            return c;
        }
    }
    xs.len().cmp(&ys.len())
}

/// Build a map value from a pair list: reject non-pairs and float
/// keys, sort by key term order, deduplicate (the later value wins
/// for a repeated key).
pub fn map_from_pairs(pairs: Vec<Value>) -> EvalResult<Value> {
    let mut out: Vec<(Value, Value)> = Vec::new();
    for p in pairs {
        let (k, v) = match p {
            Value::Tuple(items) if items.len() == 2 => {
                (items[0].clone(), items[1].clone())
            }
            _ => {
                return refusal(
                    "4012",
                    "maps:from_list/1 needs a list of {K, V} tuples".to_string(),
                );
            }
        };
        if matches!(k, Value::Float(_)) {
            return refusal(
                "4012",
                "maps: float map keys are not supported (no float-key semantics)"
                    .to_string(),
            );
        }
        out.push((k, v));
    }
    // Stable sort, so for equal keys the later pair stays later;
    // then keep the LAST of each key run (later wins).
    out.sort_by(|a, b| term_cmp(&a.0, &b.0));
    let mut dedup: Vec<(Value, Value)> = Vec::new();
    for (k, v) in out {
        if let Some(last) = dedup.last_mut() {
            if term_cmp(&last.0, &k) == Ordering::Equal {
                last.1 = v;
                continue;
            }
        }
        dedup.push((k, v));
    }
    Ok(Value::Map(
        dedup
            .into_iter()
            .map(|(k, v)| Value::Tuple(vec![k, v]))
            .collect(),
    ))
}

/// Read only a tagged map value as (key, value) pairs.
fn as_map(v: &Value, name: &str) -> EvalResult<Vec<(Value, Value)>> {
    match v {
        Value::Map(items) => {
            let mut out = Vec::new();
            for it in items {
                match it {
                    Value::Tuple(p) if p.len() == 2 => {
                        out.push((p[0].clone(), p[1].clone()))
                    }
                    _ => {
                        return refusal(
                            "4012",
                            format!("{} on non-map", name),
                        );
                    }
                }
            }
            Ok(out)
        }
        _ => refusal("4012", format!("{} on non-map", name)),
    }
}

fn map_get(pairs: &[(Value, Value)], k: &Value, name: &str) -> EvalResult<Value> {
    for (kk, vv) in pairs {
        if term_cmp(kk, k) == Ordering::Equal {
            return Ok(vv.clone());
        }
    }
    refusal("4012", format!("{} key not present", name))
}

impl Evaluator {
    /// Handle a `maps:*` remote call. Returns `Some(result)` when
    /// the (module, name, arity) is a maps call, `None` otherwise
    /// (the caller falls through to the 4010 branch).
    pub(crate) fn ev_maps_call(
        &mut self,
        module: &str,
        name: &str,
        arg_vals: &[Value],
    ) -> Option<EvalResult<Value>> {
        if module != "maps" {
            return None;
        }
        match (name, arg_vals.len()) {
            ("from_list", 1) => Some(match &arg_vals[0] {
                Value::List(items) => map_from_pairs(items.clone()),
                _ => refusal(
                    "4012",
                    "maps:from_list/1 on non-list".to_string(),
                ),
            }),
            ("get", 2) => {
                let pairs = match as_map(&arg_vals[1], "maps:get/2") {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                Some(map_get(&pairs, &arg_vals[0], "maps:get/2"))
            }
            ("get", 3) => {
                let pairs = match as_map(&arg_vals[1], "maps:get/3") {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                Some(match map_get(&pairs, &arg_vals[0], "maps:get/3") {
                    Ok(v) => Ok(v),
                    Err(_) => Ok(arg_vals[2].clone()),
                })
            }
            ("put", 3) => {
                let mut pairs = match as_map(&arg_vals[2], "maps:put/3") {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                let (k, v) = (&arg_vals[0], &arg_vals[1]);
                if matches!(k, Value::Float(_)) {
                    return Some(refusal(
                        "4012",
                        "maps: float map keys are not supported (no float-key semantics)"
                            .to_string(),
                    ));
                }
                let mut done = false;
                for (kk, vv) in pairs.iter_mut() {
                    if term_cmp(kk, k) == Ordering::Equal {
                        *vv = v.clone();
                        done = true;
                    }
                }
                if !done {
                    pairs.push((k.clone(), v.clone()));
                }
                Some(map_from_pairs(
                    pairs
                        .into_iter()
                        .map(|(k, v)| Value::Tuple(vec![k, v]))
                        .collect(),
                ))
            }
            ("update", 3) => {
                let mut pairs = match as_map(&arg_vals[2], "maps:update/3") {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                let (k, v) = (&arg_vals[0], &arg_vals[1]);
                let mut found = false;
                for (kk, vv) in pairs.iter_mut() {
                    if term_cmp(kk, k) == Ordering::Equal {
                        *vv = v.clone();
                        found = true;
                    }
                }
                if !found {
                    return Some(refusal(
                        "4012",
                        "maps:update/3 key not present".to_string(),
                    ));
                }
                Some(map_from_pairs(
                    pairs
                        .into_iter()
                        .map(|(k, v)| Value::Tuple(vec![k, v]))
                        .collect(),
                ))
            }
            ("remove", 2) => {
                let pairs = match as_map(&arg_vals[1], "maps:remove/2") {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                let kept: Vec<Value> = pairs
                    .into_iter()
                    .filter(|(k, _)| term_cmp(k, &arg_vals[0]) != Ordering::Equal)
                    .map(|(k, v)| Value::Tuple(vec![k, v]))
                    .collect();
                Some(map_from_pairs(kept))
            }
            ("size", 1) => Some(match as_map(&arg_vals[0], "maps:size/1") {
                Ok(p) => Ok(Value::Int(p.len() as i64)),
                Err(e) => Err(e),
            }),
            ("keys", 1) => Some(match as_map(&arg_vals[0], "maps:keys/1") {
                Ok(p) => Ok(Value::List(p.into_iter().map(|(k, _)| k).collect())),
                Err(e) => Err(e),
            }),
            ("values", 1) => Some(match as_map(&arg_vals[0], "maps:values/1") {
                Ok(p) => Ok(Value::List(p.into_iter().map(|(_, v)| v).collect())),
                Err(e) => Err(e),
            }),
            ("to_list", 1) => Some(match &arg_vals[0] {
                Value::Map(items) => Ok(Value::List(items.clone())),
                _ => refusal("4012", "maps:to_list/1 on non-map".to_string()),
            }),
            ("is_key", 2) => Some(match as_map(&arg_vals[1], "maps:is_key/2") {
                Ok(p) => Ok(Value::Atom(
                    p.iter()
                        .any(|(k, _)| term_cmp(k, &arg_vals[0]) == Ordering::Equal)
                        .to_string(),
                )),
                Err(e) => Err(e),
            }),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use esa_ast::value::{ev_exact, type_of_value, Env};
    use esa_ast::{Module, Node, Ty};

    fn check_call(ev: &mut Evaluator, env: &mut Env, module: Option<&str>, name: &str, arg: &str) -> EvalResult<Value> {
        ev.ev(&Node::Call {
            module: module.map(str::to_owned),
            name: name.to_owned(),
            args: vec![Node::Var(arg.to_owned())],
        }, env)
    }

    #[test]
    fn map_identity_does_not_come_from_the_pair_layout() {
        let pairs = vec![Value::Tuple(vec![Value::Atom("a".to_owned()), Value::Int(1)])];
        let list = Value::List(pairs.clone());
        let map = map_from_pairs(pairs).unwrap();
        let empty = map_from_pairs(vec![]).unwrap();
        assert!(matches!(type_of_value(&list).unwrap(), Ty::List(..)));
        assert!(matches!(type_of_value(&map).unwrap(), Ty::Map(..)));
        assert!(matches!(type_of_value(&empty).unwrap(), Ty::Map(_, _, 0)));
        assert!(!ev_exact(&list, &map));

        let mut ev = Evaluator::new(Module {
            name: None, exports: vec![], funcs: vec![], records: vec![],
        });
        let mut env = Env::from([("L".to_owned(), list.clone()), ("M".to_owned(), map),
                                 ("E".to_owned(), empty)]);
        for (var, truth) in [("L", "false"), ("M", "true"), ("E", "true")] {
            assert_eq!(check_call(&mut ev, &mut env, None, "is_map", var).unwrap(),
                       Value::Atom(truth.to_owned()));
        }
        assert_eq!(check_call(&mut ev, &mut env, Some("maps"), "to_list", "M").unwrap(), list);
        assert!(check_call(&mut ev, &mut env, Some("maps"), "size", "L").is_err());
    }
}
