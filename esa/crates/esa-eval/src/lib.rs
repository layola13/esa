//! Constant evaluator helpers: ev_match / ev_match_bin and the
//! main-print evaluation (mirrors Python evaluator helpers).
use esa_ast::{BinSize, Node, Refusal, Value};
use esa_ast::value::{atom, ev_eq, ev_exact, is_true, Env};

pub mod eval;
mod eval_call;
mod lists;
pub mod maps;
pub use eval::{EvalErr, Evaluator};

/// ev_match: pattern match. Returns Some(bindings) or None.
/// Mirrors Python ev_match exactly, including its asymmetries:
/// tuple branches check repeated-var conflicts, list branches just
/// overwrite.
pub fn ev_match(pat: &Node, val: &Value, env: &Env) -> Result<Option<Env>, Refusal> {
    match pat {
        Node::Var(name) => {
            if name == "_" {
                return Ok(Some(Env::new()));
            }
            if let Some(bound) = env.get(name) {
                return Ok(if ev_exact(bound, val) { Some(Env::new()) } else { None });
            }
            let mut out = Env::new();
            out.insert(name.clone(), val.clone());
            Ok(Some(out))
        }
        Node::Int(n) => Ok(match val {
            Value::Int(v) if v == n => Some(Env::new()),
            _ => None,
        }),
        Node::Float(f) => Ok(match val {
            Value::Int(v) => {
                if (*v as f64) == *f { Some(Env::new()) } else { None }
            }
            Value::Float(v) => {
                if v == f { Some(Env::new()) } else { None }
            }
            _ => None,
        }),
        Node::Atom(name) => Ok(match val {
            Value::Atom(v) if v == name => Some(Env::new()),
            _ => None,
        }),
        Node::Str(s) => {
            let want: Vec<i64> = s.chars().map(|c| c as i64).collect();
            Ok(match val {
                Value::List(items)
                    if items.len() == want.len()
                        && items.iter().zip(want.iter()).all(|(x, y)| {
                            matches!(x, Value::Int(i) if i == y)
                        }) =>
                {
                    Some(Env::new())
                }
                _ => None,
            })
        }
        Node::BinStr(s) => {
            let want = s.as_bytes();
            Ok(match val {
                Value::Bytes(b) if b.as_slice() == want => Some(Env::new()),
                _ => None,
            })
        }
        Node::Tuple(items) => {
            let vals = match val {
                Value::Tuple(v) if v.len() == items.len() => v,
                _ => return Ok(None),
            };
            let mut out = Env::new();
            for (p, v) in items.iter().zip(vals.iter()) {
                let b = match ev_match(p, v, env)? {
                    Some(b) => b,
                    None => return Ok(None),
                };
                for (k, vv) in b {
                    if let Some(old) = out.get(&k) {
                        if !ev_eq(old, &vv) {
                            return Ok(None);
                        }
                    }
                    out.insert(k, vv);
                }
            }
            Ok(Some(out))
        }
        Node::List { items, tail } => {
            let vals = match val {
                Value::List(v) => v,
                _ => return Ok(None),
            };
            match tail {
                None => {
                    if vals.len() != items.len() {
                        return Ok(None);
                    }
                    let mut out = Env::new();
                    for (p, v) in items.iter().zip(vals.iter()) {
                        let b = match ev_match(p, v, env)? {
                            Some(b) => b,
                            None => return Ok(None),
                        };
                        out.extend(b);
                    }
                    Ok(Some(out))
                }
                Some(tail_pat) => {
                    if vals.len() < items.len() {
                        return Ok(None);
                    }
                    let mut out = Env::new();
                    for (p, v) in items.iter().zip(vals.iter().take(items.len())) {
                        let b = match ev_match(p, v, env)? {
                            Some(b) => b,
                            None => return Ok(None),
                        };
                        out.extend(b);
                    }
                    let rest = Value::List(vals[items.len()..].to_vec());
                    let b = match ev_match(tail_pat, &rest, env)? {
                        Some(b) => b,
                        None => return Ok(None),
                    };
                    out.extend(b);
                    Ok(Some(out))
                }
            }
        }
        Node::Bin { segs } => ev_match_bin(segs, val, env),
        _ => Err(Refusal::new(
            "4014",
            format!("unsupported pattern kind {}", pat.kind()),
        )),
    }
}

fn bits_of(bytes: &[u8]) -> Vec<u8> {
    let mut bits = Vec::with_capacity(bytes.len() * 8);
    for b in bytes {
        for k in (0..8).rev() {
            bits.push((b >> k) & 1);
        }
    }
    bits
}

fn bits_to_bytes(bits: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for chunk in bits.chunks(8) {
        let mut bb = 0u8;
        for bit in chunk {
            bb = (bb << 1) | bit;
        }
        out.push(bb);
    }
    out
}

pub fn ev_match_bin(
    segs: &[Node],
    val: &Value,
    env: &Env,
) -> Result<Option<Env>, Refusal> {
    // DEF-ESA-DUAL-SLICE-BADMATCH (muse 47680): a binary pattern
    // matches a binary (Bytes) only. A list scrutinee -- a string
    // is a char list -- never matches; BEAM raises badmatch. The
    // G23 extension that read the list elements as bytes is
    // abolished. Returning None lets each caller fail correctly:
    // match statements, fun application and foldl raise 4012, case
    // clauses try the next clause.
    let bytes = match val {
        Value::Bytes(b) => b.clone(),
        _ => return Ok(None),
    };
    let bits = bits_of(&bytes);
    let mut out = Env::new();
    let mut pos = 0usize;
    let total = bits.len();
    for seg in segs {
        if let Node::BinStr(s) = seg {
            let wbits = bits_of(s.as_bytes());
            if bits.len() < pos + wbits.len() || bits[pos..pos + wbits.len()] != wbits[..] {
                return Ok(None);
            }
            pos += wbits.len();
            continue;
        }
        let (e, size, typ) = match seg {
            Node::BinSeg { e, size, typ } => (e, size, typ),
            _ => {
                return Err(Refusal::new(
                    "4014",
                    "unsupported binary pattern element".to_string(),
                ))
            }
        };
        if typ == "binary" {
            match size {
                BinSize::None => {
                    let nbits = total - pos;
                    if nbits % 8 != 0 {
                        return Ok(None);
                    }
                    let raw = bits_to_bytes(&bits[pos..total]);
                    if let Node::Var(name) = &**e {
                        out.insert(name.clone(), Value::Bytes(raw));
                    }
                    pos = total;
                }
                _ => {
                    let sz: i64 = match size {
                        BinSize::Lit(n) => *n,
                        BinSize::Var(name) => {
                            let sv = out.get(name).or_else(|| env.get(name));
                            match sv {
                                Some(Value::Int(i)) => *i,
                                _ => {
                                    return Err(Refusal::new(
                                        "4004",
                                        "binary segment size var unbound".to_string(),
                                    ))
                                }
                            }
                        }
                        BinSize::None => unreachable!(),
                    };
                    let nbits = (sz * 8) as usize;
                    if pos + nbits > total {
                        return Ok(None);
                    }
                    let raw = bits_to_bytes(&bits[pos..pos + nbits]);
                    if let Node::Var(name) = &**e {
                        out.insert(name.clone(), Value::Bytes(raw));
                    }
                    pos += nbits;
                }
            }
            continue;
        }
        // integer segment
        let sz: i64 = match size {
            BinSize::None => 8,
            BinSize::Lit(n) => *n,
            BinSize::Var(name) => {
                let sv = out.get(name).or_else(|| env.get(name));
                match sv {
                    Some(Value::Int(i)) => *i,
                    _ => {
                        return Err(Refusal::new(
                            "4004",
                            "binary segment size var unbound".to_string(),
                        ))
                    }
                }
            }
        };
        let szu = sz as usize;
        if pos + szu > total {
            return Ok(None);
        }
        let mut v: i64 = 0;
        for bit in &bits[pos..pos + szu] {
            v = (v << 1) | (*bit as i64);
        }
        pos += szu;
        match &**e {
            Node::Var(name) => {
                out.insert(name.clone(), Value::Int(v));
            }
            Node::Int(n) => {
                if v != *n {
                    return Ok(None);
                }
            }
            _ => {
                return Err(Refusal::new(
                    "4014",
                    "unsupported binary pattern element".to_string(),
                ))
            }
        }
    }
    Ok(Some(out))
}

/// Evaluate main/0's io:format calls; returns (fmt, [values]) list.
/// Mirrors Python eval_main_prints.
pub fn eval_main_prints(
    module: &esa_ast::Module,
) -> Result<Vec<(String, Vec<Value>)>, crate::EvalErr> {
    let mut ev = crate::Evaluator::new(module.clone());
    let main = match module.get_func(&("main".to_string(), 0)) {
        Some(m) => m,
        None => {
            return Err(crate::EvalErr::Ref(Refusal::new(
                "4012",
                "no main/0".to_string(),
            )))
        }
    };
    let mut out = Vec::new();
    let mut env = Env::new();
    for stmt in &main[0].body {
        ev_stmt_prints(&mut ev, stmt, &mut env, &mut out)?;
    }
    Ok(out)
}

fn ev_stmt_prints(
    ev: &mut crate::Evaluator,
    node: &Node,
    env: &mut Env,
    out: &mut Vec<(String, Vec<Value>)>,
) -> Result<(), crate::EvalErr> {
    if let Node::Match { pat, expr } = node {
        let v = ev.ev(expr, env)?;
        if let Some(b) = ev_match(pat, &v, env)? {
            env.extend(b);
        }
        return Ok(());
    }
    if let Node::Call { module, name, args } = node {
        if module.as_deref() == Some("io") && name == "format" {
            let fmt = match &args[0] {
                Node::Str(s) => s.clone(),
                _ => {
                    return Err(crate::EvalErr::Ref(Refusal::new(
                        "4012",
                        "io:format with non-literal format".to_string(),
                    )))
                }
            };
            let mut vals = Vec::new();
            if args.len() > 1 {
                if let Node::List { items, tail: None } = &args[1] {
                    for a in items {
                        vals.push(ev.ev(a, env)?);
                    }
                }
            }
            out.push((fmt, vals));
            return Ok(());
        }
    }
    ev.ev(node, env)?;
    Ok(())
}

/// is_true re-export for convenience.
pub fn is_true_pub(v: &Value) -> bool {
    is_true(v)
}

pub fn atom_pub(name: &str) -> Value {
    atom(name)
}
