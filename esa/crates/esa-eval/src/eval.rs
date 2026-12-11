//! The constant evaluator (mirrors Python Evaluator).
use crate::ev_match;
use crate::maps::term_cmp;
use esa_ast::value::{as_f64, as_i64, atom, ev_eq, ev_exact, ev_num, is_true, Env};
use std::cmp::Ordering;
use esa_ast::{BinSize, FnKey, Module, Node, Refusal, Ty, Value};

/// Evaluation failure: a refusal, or division by zero (caught by try).
#[derive(Debug)]
pub enum EvalErr {
    Ref(Refusal),
    DivZero,
}

impl From<Refusal> for EvalErr {
    fn from(r: Refusal) -> EvalErr {
        EvalErr::Ref(r)
    }
}

/// Maximum evaluator recursion depth (G11 Item 4): deep-recursion
/// programs (e.g. sum_to(100000): 100001 levels) need a complete
/// trace; the cap stays as the loud-refusal bound for
/// non-terminating programs (4012 "recursion too deep in
/// evaluation"). The infer_params main run executes on a dedicated
/// big-stack thread (run_main_trace below), so the cap is sized
/// against that stack, not the 8 MiB main-thread stack.
///
/// Stack size for every thread that evaluates or lowers Erlang
/// code (trace thread here, whole CLI run in esa-cli main): the
/// debug build's evaluator frames run ~10-16 KiB per recursion
/// level, so 100001 levels need >1 GiB (measured: 1 GiB
/// overflows) and the 200000 cap needs ~3.2 GiB; 8 GiB leaves
/// margin for the 150000-level calibration probe. The stack is
/// virtual reservation — only touched pages commit (peak RSS at
/// the cap is ~3.2 GiB on a 16 GiB box).
pub const EVAL_STACK_SIZE: usize = 8 * 1024 * 1024 * 1024;
pub const EVAL_MAX_DEPTH: usize = 200_000;

pub type EvalResult<T> = Result<T, EvalErr>;

/// Run main/0's trace evaluation on a dedicated thread with a 1 GiB
/// stack (G11 Item 4), and return the collected trace. Deep
/// recursion (100k+ levels) would overflow the default 8 MiB stack;
/// the big-stack thread keeps the trace complete so param/return
/// types and list sizes are real instead of Unknown. If the thread
/// cannot spawn, fall back to the inline run (old behaviour: a
/// partial trace, capped at EVAL_MAX_DEPTH). If the thread panics,
/// return an empty trace: downstream inference then refuses loudly
/// (4011 "no type for param") instead of crashing.
pub fn run_main_trace(module: Module, body: &[Node]) -> Vec<(FnKey, TraceEntry)> {
    let body = body.to_vec();
    let module2 = module.clone();
    let body2 = body.clone();
    let spawned = std::thread::Builder::new()
        .stack_size(EVAL_STACK_SIZE)
        .spawn(move || {
            let mut ev = Evaluator::new(module2);
            let mut env = Env::new();
            let _ = ev.ev_body(&body2, &mut env);
            ev.trace
        });
    match spawned {
        Ok(handle) => handle.join().unwrap_or_default(),
        Err(_) => {
            let mut ev = Evaluator::new(module);
            let mut env = Env::new();
            let _ = ev.ev_body(&body, &mut env);
            ev.trace
        }
    }
}

/// Element type of an empty list is unknowable: normalize
/// List(_, 0) to List(Unknown, 0) before the trace joins it, so
/// a `[]` seed does not poison the element type (G11 Item 5:
/// add_all/2 accumulates atoms onto `[]`; the old List(I64, 0)
/// default made the trace claim I64 elements, and the list-return
/// builder then refused 4011 on the Atom mismatch). Unknown is
/// the join unit, so a later non-empty observation fixes the
/// element type; a param that only ever sees `[]` stays
/// List(Unknown, 0).
pub(crate) fn trace_ty(t: Ty) -> Ty {
    if let Ty::List(_, 0) = t {
        Ty::List(Box::new(Ty::Unknown), 0)
    } else {
        t
    }
}

pub(crate) fn refusal<T>(code: &str, msg: String) -> EvalResult<T> {
    Err(EvalErr::Ref(Refusal::new(code, msg)))
}

#[derive(Debug, Clone)]
pub struct TraceEntry {
    pub args: Vec<Ty>,
    pub ret: Ty,
}

pub struct Evaluator {
    pub module: Module,
    pub depth: usize,
    pub trace: Vec<(FnKey, TraceEntry)>,
}

impl Evaluator {
    pub fn new(module: Module) -> Evaluator {
        Evaluator { module, depth: 0, trace: Vec::new() }
    }

    pub(crate) fn trace_entry(&mut self, key: &FnKey, arity: usize) -> &mut TraceEntry {
        if !self.trace.iter().any(|(k, _)| k == key) {
            self.trace.push((
                key.clone(),
                TraceEntry { args: vec![Ty::Unknown; arity], ret: Ty::Unknown },
            ));
        }
        self.trace
            .iter_mut()
            .find(|(k, _)| k == key)
            .map(|(_, e)| e)
            .unwrap()
    }

    pub fn ev(&mut self, node: &Node, env: &mut Env) -> EvalResult<Value> {
        match node {
            Node::Int(v) => Ok(Value::Int(*v)),
            Node::Float(v) => Ok(Value::Float(*v)),
            Node::Atom(name) => Ok(atom(name)),
            Node::Var(name) => {
                if name == "_" {
                    return refusal("4012", "wildcard used as value".to_string());
                }
                match env.get(name) {
                    Some(v) => Ok(v.clone()),
                    None => {
                        refusal("4011", format!("unbound variable {}", name))
                    }
                }
            }
            Node::Str(s) => Ok(Value::List(s.chars().map(|c| Value::Int(c as i64)).collect())),
            Node::BinStr(s) => Ok(Value::Bytes(s.as_bytes().to_vec())),
            Node::Tuple(items) => {
                let mut vals = Vec::new();
                for x in items {
                    vals.push(self.ev(x, env)?);
                }
                Ok(Value::Tuple(vals))
            }
            Node::List { items, tail } => {
                let mut vals = Vec::new();
                for x in items {
                    vals.push(self.ev(x, env)?);
                }
                if let Some(t) = tail {
                    let tv = self.ev(t, env)?;
                    match tv {
                        Value::List(mut rest) => {
                            vals.append(&mut rest);
                            Ok(Value::List(vals))
                        }
                        _ => refusal("4012", "improper list tail in evaluation".to_string()),
                    }
                } else {
                    Ok(Value::List(vals))
                }
            }
            Node::Bin { segs } => self.ev_bin(segs, env),
            Node::BinOp { .. } => self.ev_binop(node, env),
            Node::UnOp { op, e } => {
                let v = self.ev(e, env)?;
                match op.as_str() {
                    "-" => {
                        let n = ev_num(&v)?;
                        Ok(match n {
                            Value::Int(i) => Value::Int(-i),
                            Value::Float(f) => Value::Float(-f),
                            _ => unreachable!(),
                        })
                    }
                    "not" => Ok(atom(if is_true(&v) { "false" } else { "true" })),
                    _ => refusal("4012", "bad unary op".to_string()),
                }
            }
            Node::Call { .. } => self.ev_call(node, env),
            Node::Match { pat, expr } => {
                let v = self.ev(expr, env)?;
                let b = ev_match(pat, &v, env)?;
                match b {
                    Some(bindings) => {
                        env.extend(bindings);
                        Ok(v)
                    }
                    None => refusal("4012", "match failed in constant evaluation".to_string()),
                }
            }
            Node::Case { expr, clauses } => {
                let v = self.ev(expr, env)?;
                for cl in clauses {
                    let b = ev_match(&cl.pat, &v, env)?;
                    let b = match b {
                        Some(b) => b,
                        None => continue,
                    };
                    let mut env2 = env.clone();
                    env2.extend(b);
                    if let Some(guard) = &cl.guard {
                        if !self.ev_guard(guard, &mut env2)? {
                            continue;
                        }
                    }
                    return self.ev_body(&cl.body, &mut env2);
                }
                refusal("4012", "case_clause in constant evaluation".to_string())
            }
            Node::Comp { .. } => self.ev_comp(node, env),
            Node::Begin { body } => self.ev_body(body, env),
            Node::Fun { params, body } => Ok(Value::Fun(
                params.clone(),
                body.clone(),
                env.clone(),
            )),
            Node::FunRef { name, arity } => {
                // G4 item 3: a `fun name/arity` capture resolves to the
                // named function's single clause, so higher-order calls
                // (map/filter/foldl) and the trace can evaluate it.
                // Capturing a multi-clause function is refused 4007:
                // inlining would need a dispatch the emitter cannot
                // build for a bare fun value.
                let key: FnKey = (name.clone(), *arity as usize);
                let clauses = match self.module.get_func(&key) {
                    Some(c) => c.clone(),
                    None => {
                        return refusal(
                            "4007",
                            format!("fun reference to unknown function {}/{}", name, arity),
                        )
                    }
                };
                if clauses.len() != 1 {
                    return refusal(
                        "4007",
                        "fun capture of multi-clause function not supported".to_string(),
                    );
                }
                Ok(Value::Fun(
                    clauses[0].args.clone(),
                    clauses[0].body.clone(),
                    env.clone(),
                ))
            }
            Node::Try {
                body,
                of_clauses,
                catch_body,
            } => {
                let v = match self.ev_body(body, env) {
                    Ok(v) => v,
                    Err(EvalErr::DivZero) => return self.ev_body(catch_body, env),
                    Err(e) => return Err(e),
                };
                if of_clauses.is_empty() {
                    return Ok(v);
                }
                // G13 (C8): match the body value against the
                // of-clauses (same shape as the Case arm above); a
                // DivZero inside an of-body falls through to the
                // catch; no matching clause is an error.
                for cl in of_clauses {
                    let b = ev_match(&cl.pat, &v, env)?;
                    let b = match b {
                        Some(b) => b,
                        None => continue,
                    };
                    let mut env2 = env.clone();
                    env2.extend(b);
                    if let Some(guard) = &cl.guard {
                        if !self.ev_guard(guard, &mut env2)? {
                            continue;
                        }
                    }
                    return match self.ev_body(&cl.body, &mut env2) {
                        Ok(r) => Ok(r),
                        Err(EvalErr::DivZero) => self.ev_body(catch_body, env),
                        Err(e) => Err(e),
                    };
                }
                refusal("4012", "try..of no clause matches".to_string())
            }
            Node::Send { .. } | Node::Receive { .. } => {
                refusal("4012", "actor construct in constant evaluation".to_string())
            }
            Node::BinSeg { .. } | Node::Acc => {
                refusal("4012", format!("cannot evaluate {}", node.kind()))
            }
        }
    }

    pub fn ev_body(&mut self, body: &[Node], env: &mut Env) -> EvalResult<Value> {
        let mut v = Value::Int(0);
        for e in body {
            v = self.ev(e, env)?;
        }
        Ok(v)
    }

    pub fn ev_guard(&mut self, tests: &[Node], env: &mut Env) -> EvalResult<bool> {
        for t in tests {
            let v = self.ev(t, env)?;
            if !is_true(&v) {
                return Ok(false);
            }
        }
        Ok(true)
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

    pub fn ev_bin(&mut self, segs: &[Node], env: &mut Env) -> EvalResult<Value> {
        let mut bits: Vec<u8> = Vec::new();
        for seg in segs {
            if let Node::BinStr(s) = seg {
                bits.extend(Self::bits_of(s.as_bytes()));
                continue;
            }
            let (e, size, typ) = match seg {
                Node::BinSeg { e, size, typ } => (e, size, typ),
                _ => return refusal("4012", "bad binary segment".to_string()),
            };
            let v = self.ev(e, env)?;
            if typ == "binary" {
                let raw: Vec<u8> = match &v {
                    Value::Bytes(b) => b.clone(),
                    Value::List(items) => items
                        .iter()
                        .map(|x| as_i64(x) as u8)
                        .collect(),
                    _ => {
                        return refusal(
                            "4012",
                            "binary segment value not bytes".to_string(),
                        )
                    }
                };
                bits.extend(Self::bits_of(&raw));
                continue;
            }
            let size_n: i64 = match size {
                BinSize::None => 8,
                BinSize::Lit(n) => *n,
                BinSize::Var(_) => {
                    let sv = self.ev(&Node::Var(match size {
                        BinSize::Var(n) => n.clone(),
                        _ => unreachable!(),
                    }), env)?;
                    as_i64(&ev_num(&sv)?)
                }
            };
            let iv = as_i64(&ev_num(&v)?);
            if iv < 0 || iv >= (1i64 << size_n) {
                return refusal("4012", "binary segment value out of range".to_string());
            }
            for k in (0..size_n).rev() {
                bits.push(((iv >> k) & 1) as u8);
            }
        }
        if bits.len() % 8 != 0 {
            return refusal("4004", "binary not byte-aligned".to_string());
        }
        let mut out = Vec::new();
        for chunk in bits.chunks(8) {
            let mut b = 0u8;
            for bit in chunk {
                b = (b << 1) | bit;
            }
            out.push(b);
        }
        Ok(Value::Bytes(out))
    }

    pub fn ev_binop(&mut self, node: &Node, env: &mut Env) -> EvalResult<Value> {
        let (op, lnode, rnode) = match node {
            Node::BinOp { op, l, r } => (op.clone(), l.clone(), r.clone()),
            _ => unreachable!(),
        };
        match op.as_str() {
            "andalso" => {
                let l = self.ev(&lnode, env)?;
                if !is_true(&l) {
                    return Ok(atom("false"));
                }
                let r = self.ev(&rnode, env)?;
                Ok(atom(if is_true(&r) { "true" } else { "false" }))
            }
            "orelse" => {
                let l = self.ev(&lnode, env)?;
                if is_true(&l) {
                    return Ok(atom("true"));
                }
                let r = self.ev(&rnode, env)?;
                Ok(atom(if is_true(&r) { "true" } else { "false" }))
            }
            "and" => {
                let l = self.ev(&lnode, env)?;
                let r = self.ev(&rnode, env)?;
                Ok(atom(if is_true(&l) && is_true(&r) { "true" } else { "false" }))
            }
            "or" => {
                let l = self.ev(&lnode, env)?;
                let r = self.ev(&rnode, env)?;
                Ok(atom(if is_true(&l) || is_true(&r) { "true" } else { "false" }))
            }
            "==" | "/=" | "=:= " | "=:=" | "=/=" | "=<" | "<" | ">" | ">=" => {
                let l = self.ev(&lnode, env)?;
                let r = self.ev(&rnode, env)?;
                let res = match op.as_str() {
                    "==" => ev_eq(&l, &r),
                    "/=" => !ev_eq(&l, &r),
                    "=:= " | "=:=" => ev_exact(&l, &r),
                    "=/=" => !ev_exact(&l, &r),
                    _ => {
                        // G21: ordering involving a binary goes
                        // through Erlang term order (term_cmp:
                        // binaries byte-wise, mixed by rank) so
                        // the tracer can evaluate ordering
                        // comparisons past binary literals — without
                        // it the trace aborts at the first such
                        // comparison and helpers called later lose
                        // their param types (4011 "no type for
                        // param"). Pairs with no binary keep the
                        // numeric path (and its failure) exactly.
                        // G27: an atom on either side takes the
                        // same term_cmp path (atoms order
                        // alphabetically, number < atom) — without
                        // it the trace aborts at the first atom
                        // ordering and a Dual function called later
                        // loses its float form, so the emitter
                        // mistypes it as Atom and refuses 4011
                        // "cannot coerce F64 to Atom" in its body
                        // (census q_dual_ord_atom).
                        // G29: a list on either side takes the same
                        // term_cmp path (lists order lexicographically
                        // per Erlang; see maps::list_cmp) — without
                        // it the trace aborts at the first list
                        // ordering and helpers called later lose their
                        // param types (4011 "no type for param").
                        if matches!(&l, Value::Bytes(_))
                            || matches!(&r, Value::Bytes(_))
                            || matches!(&l, Value::Atom(_))
                            || matches!(&r, Value::Atom(_))
                            || matches!(&l, Value::List(_) | Value::Map(_))
                            || matches!(&r, Value::List(_) | Value::Map(_))
                        {
                            let ord = term_cmp(&l, &r);
                            match op.as_str() {
                                "=<" => ord != Ordering::Greater,
                                "<" => ord == Ordering::Less,
                                ">" => ord == Ordering::Greater,
                                ">=" => ord != Ordering::Less,
                                _ => unreachable!(),
                            }
                        } else {
                            let a = as_f64(&ev_num(&l)?);
                            let b = as_f64(&ev_num(&r)?);
                            match op.as_str() {
                                "=<" => a <= b,
                                "<" => a < b,
                                ">" => a > b,
                                ">=" => a >= b,
                                _ => unreachable!(),
                            }
                        }
                    }
                };
                Ok(atom(if res { "true" } else { "false" }))
            }
            "++" => {
                let l = self.ev(&lnode, env)?;
                let r = self.ev(&rnode, env)?;
                match (l, r) {
                    (Value::List(mut a), Value::List(b)) => {
                        a.extend(b);
                        Ok(Value::List(a))
                    }
                    _ => refusal("4012", "++ on non-list".to_string()),
                }
            }
            "--" => {
                let l = self.ev(&lnode, env)?;
                let r = self.ev(&rnode, env)?;
                match (l, r) {
                    (Value::List(a), Value::List(b)) => {
                        let mut out = a;
                        for x in b {
                            if let Some(pos) = out.iter().position(|y| ev_eq(y, &x)) {
                                out.remove(pos);
                            }
                        }
                        Ok(Value::List(out))
                    }
                    _ => refusal("4012", "-- on non-list".to_string()),
                }
            }
            _ => {
                let l = self.ev(&lnode, env)?;
                let r = self.ev(&rnode, env)?;
                match op.as_str() {
                    "+" => Ok(num_add(&l, &r)?),
                    "-" => Ok(num_sub(&l, &r)?),
                    "*" => Ok(num_mul(&l, &r)?),
                    "/" => {
                        let a = as_f64(&ev_num(&l)?);
                        let b = as_f64(&ev_num(&r)?);
                        if b == 0.0 {
                            return Err(EvalErr::DivZero);
                        }
                        Ok(Value::Float(a / b))
                    }
                    "div" => {
                        let a = as_i64(&ev_num(&l)?);
                        let b = as_i64(&ev_num(&r)?);
                        if b == 0 {
                            return Err(EvalErr::DivZero);
                        }
                        Ok(Value::Int(a.div_euclid(b)))
                    }
                    "rem" => {
                        let a = as_i64(&ev_num(&l)?);
                        let b = as_i64(&ev_num(&r)?);
                        if b == 0 {
                            return Err(EvalErr::DivZero);
                        }
                        Ok(Value::Int(a.rem_euclid(b)))
                    }
                    _ => refusal("4012", format!("bad binary op {}", op)),
                }
            }
        }
    }

    pub fn ev_comp(&mut self, node: &Node, env: &mut Env) -> EvalResult<Value> {
        let (expr, gens) = match node {
            Node::Comp { expr, gens } => (expr, gens),
            _ => unreachable!(),
        };
        if gens[0].0.is_none() {
            return refusal("4005", "comprehension needs a generator".to_string());
        }
        if gens[1..].iter().any(|g| g.0.is_some()) {
            return refusal("4005", "only single-generator comprehensions".to_string());
        }
        let (pat, src) = &gens[0];
        let pat = pat.as_ref().unwrap();
        let items = self.ev(src, env)?;
        let items = match items {
            Value::List(v) => v,
            _ => return refusal("4005", "comprehension over non-list".to_string()),
        };
        let mut out = Vec::new();
        for v in items {
            let b = match ev_match(pat, &v, env)? {
                Some(b) => b,
                None => continue,
            };
            let mut env2 = env.clone();
            env2.extend(b);
            let mut ok = true;
            for f in &gens[1..] {
                let fv = self.ev(&f.1, &mut env2)?;
                if !is_true(&fv) {
                    ok = false;
                    break;
                }
            }
            if ok {
                out.push(self.ev(expr, &mut env2)?);
            }
        }
        Ok(Value::List(out))
    }

}

pub(crate) fn num_add(a: &Value, b: &Value) -> EvalResult<Value> {
    let (a, b) = (ev_num(a)?, ev_num(b)?);
    Ok(match (a, b) {
        (Value::Int(x), Value::Int(y)) => Value::Int(x + y),
        (x, y) => Value::Float(as_f64(&x) + as_f64(&y)),
    })
}

fn num_sub(a: &Value, b: &Value) -> EvalResult<Value> {
    let (a, b) = (ev_num(a)?, ev_num(b)?);
    Ok(match (a, b) {
        (Value::Int(x), Value::Int(y)) => Value::Int(x - y),
        (x, y) => Value::Float(as_f64(&x) - as_f64(&y)),
    })
}

fn num_mul(a: &Value, b: &Value) -> EvalResult<Value> {
    let (a, b) = (ev_num(a)?, ev_num(b)?);
    Ok(match (a, b) {
        (Value::Int(x), Value::Int(y)) => Value::Int(x * y),
        (x, y) => Value::Float(as_f64(&x) * as_f64(&y)),
    })
}
