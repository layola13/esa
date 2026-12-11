//! G13 BIF lowering (C1-C4): erlang abs/round/trunc/min/max,
//! atom_to_list/integer_to_list/list_to_atom/tuple_size/element,
//! lists duplicate/keyfind/member/seq/reverse, string tokens.
//!
//! Static-first: the tracer is tried on the whole call; when it
//! succeeds the result is lowered from its static value (a Value
//! converted back to a Node and lowered with the existing
//! machinery). Dynamic paths exist only where the design allows
//! them (abs/round/trunc/min/max, integer_to_list, lists
//! member/seq/duplicate/reverse, element with a static index).
//! Everything else dynamic is a loud 4012.
//!
//! One known limit, documented in RESULT-gate13 and narrowed in
//! G15 (K4): the static result of string:tokens/2 is a list of
//! char lists, emitted as a nested array [[97], [98], ...] (the
//! G13 zero-filled placeholder is gone, so a runtime index via
//! lists:nth/2 reads the true element). The nested-array form
//! needs uniform inner lengths — non-uniform token lengths are
//! refused 4012 loudly. Only the length and the static value
//! (used by ~p printing) were meaningful before; now the array
//! itself is meaningful too.

use esa_ast::ty::Ty;
use esa_ast::value::{type_of_value, Env};
use esa_ast::{Code, Node, Refusal, Val, Value};

use crate::expr::VEnv;
use crate::Writer;

use crate::Translator;

/// Convert a static value back to a Node, for lowering a static
/// BIF result with the existing machinery. Returns None for
/// values with no Node form (Bytes).
pub(crate) fn value_to_node(v: &Value) -> Option<Node> {
    match v {
        Value::Int(n) => Some(Node::Int(*n)),
        Value::Float(f) => Some(Node::Float(*f)),
        Value::Atom(a) => Some(Node::Atom(a.clone())),
        Value::Tuple(items) => {
            let mut ns = Vec::new();
            for x in items {
                ns.push(value_to_node(x)?);
            }
            Some(Node::Tuple(ns))
        }
        Value::List(items) => {
            let mut ns = Vec::new();
            for x in items {
                ns.push(value_to_node(x)?);
            }
            Some(Node::List {
                items: ns,
                tail: None,
            })
        }
        Value::Bytes(_) | Value::Map(_) => None,
        Value::Fun(_, _, _) => None,
    }
}

/// True when the value contains a list/tuple/bytes below the top
/// level, or a top-level list of non-scalar elements — i.e. the
/// value has no plain array representation.
fn has_nested(v: &Value) -> bool {
    match v {
        Value::List(items) => items
            .iter()
            .any(|x| matches!(x, Value::List(_) | Value::Tuple(_) | Value::Bytes(_))),
        Value::Tuple(items) => items
            .iter()
            .any(|x| matches!(x, Value::List(_) | Value::Tuple(_) | Value::Bytes(_))),
        _ => false,
    }
}

fn is_char_list(v: &Value) -> bool {
    match v {
        Value::List(items) => items
            .iter()
            .all(|x| matches!(x, Value::Int(n) if (0..=255).contains(n))),
        _ => false,
    }
}

/// Apply a unary numeric BIF to a static value (for statik
/// propagation on the dynamic paths).
fn apply_num_unary(name: &str, v: &Value) -> Option<Value> {
    match (name, v) {
        ("abs", Value::Int(n)) => Some(Value::Int(n.checked_abs()?)),
        ("abs", Value::Float(f)) => Some(Value::Float(f.abs())),
        ("round", Value::Int(n)) => Some(Value::Int(*n)),
        ("round", Value::Float(f)) => Some(Value::Int(f.round() as i64)),
        ("trunc", Value::Int(n)) => Some(Value::Int(*n)),
        ("trunc", Value::Float(f)) => Some(Value::Int(*f as i64)),
        _ => None,
    }
}

impl Translator {
    /// Lower an erlang:/lists:/string: BIF call from G13 (C1-C4).
    /// Returns None when the call is not one of them (the caller
    /// falls through to the generic unsupported-remote refusal).
    pub(crate) fn lower_bif(
        &mut self,
        module: Option<&str>,
        name: &str,
        node: &Node,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Option<Result<Val, Refusal>> {
        // The erlang BIFs are auto-imported: both `abs(X)` and
        // `erlang:abs(X)` are valid Erlang and mean the same call.
        // lists:/string: BIFs only take their module prefix.
        let is_erlang = |n: &str, a: usize| {
            (module.is_none() || module == Some("erlang")) && name == n && args.len() == a
        };
        let is_lists = |n: &str, a: usize| {
            module == Some("lists") && name == n && args.len() == a
        };
        let is_string = |n: &str, a: usize| {
            module == Some("string") && name == n && args.len() == a
        };
        if !(is_erlang("abs", 1)
            || is_erlang("round", 1)
            || is_erlang("trunc", 1)
            || is_erlang("min", 2)
            || is_erlang("max", 2)
            || is_erlang("atom_to_list", 1)
            || is_erlang("integer_to_list", 1)
            || is_erlang("list_to_atom", 1)
            || is_erlang("tuple_size", 1)
            || is_erlang("element", 2)
            || is_lists("duplicate", 2)
            || is_lists("keyfind", 3)
            || is_lists("member", 2)
            || is_lists("seq", 2)
            || is_lists("reverse", 1)
            || is_string("tokens", 2))
        {
            return None;
        }
        // Static-first: try the tracer on the whole call. The
        // tracer only knows the erlang BIFs in their unqualified
        // form, so evaluate the local-form node for those.
        let ev_node = if module == Some("erlang") {
            Node::Call {
                module: None,
                name: name.to_string(),
                args: args.to_vec(),
            }
        } else {
            node.clone()
        };
        if let Ok(sv) = self.ev.ev(&ev_node, &mut Env::new()) {
            if has_nested(&sv) {
                // string:tokens/2 is the only BIF whose static
                // result is nested (a list of char lists). G15
                // (K4): emit the real nested array [[97], [98],
                // ...] instead of the G13 zero placeholder, so a
                // runtime index (lists:nth/2) reads the true
                // element. The inner char lists must share one
                // length (join_types silently takes the max, so
                // non-uniform lengths are refused here rather
                // than mistyped); a non-string element is refused
                // the same way.
                if module == Some("string") && name == "tokens" {
                    if let Value::List(items) = &sv {
                        let et = match type_of_value(&sv) {
                            Ok(t) => t,
                            Err(e) => return Some(Err(e)),
                        };
                        if !items.iter().all(|x| is_char_list(x)) {
                            return Some(Err(Refusal::new(
                                "4012",
                                "string:tokens/2 result has non-string element".to_string(),
                            )));
                        }
                        if let Some(first) = items.first() {
                            let inner_len = match first {
                                Value::List(cs) => cs.len(),
                                _ => unreachable!(),
                            };
                            if items.iter().any(|x| match x {
                                Value::List(cs) => cs.len() != inner_len,
                                _ => true,
                            }) {
                                return Some(Err(Refusal::new(
                                    "4012",
                                    "string:tokens/2 result has non-uniform token lengths"
                                        .to_string(),
                                )));
                            }
                        }
                        let mut parts: Vec<String> = Vec::new();
                        for it in items {
                            if let Value::List(chars) = it {
                                let inner: Vec<String> = chars
                                    .iter()
                                    .map(|x| match x {
                                        Value::Int(n) => n.to_string(),
                                        _ => unreachable!(),
                                    })
                                    .collect();
                                parts.push(format!("[{}]", inner.join(", ")));
                            }
                        }
                        let arr = format!("[{}]", parts.join(", "));
                        return Some(Ok(Val::new(
                            Code::Pair(arr, items.len().to_string()),
                            et,
                            Some(sv),
                        )));
                    }
                }
                return Some(Err(Refusal::new(
                    "4012",
                    "nested BIF result not supported in emission".to_string(),
                )));
            }
            // A static (tag, payload) pair cannot go through
            // lower_expr: a tuple literal needs a target struct
            // there. Build the Pair value directly instead. The
            // tag code comes from the current function's atom
            // table when present (the pair is forwarded as-is by
            // call sites), else the global table. Only scalar
            // payloads have a single-slot form; a list/tuple
            // payload is refused loudly.
            if let Value::Tuple(items) = &sv {
                if items.len() == 2 && matches!(items[0], Value::Atom(_)) {
                    let tag_name = match &items[0] {
                        Value::Atom(a) => a.clone(),
                        _ => unreachable!(),
                    };
                    let tag_code = match atoms {
                        Some(table) => match table
                            .iter()
                            .find(|(n, _)| *n == tag_name)
                        {
                            Some((_, c)) => *c,
                            None => self.atom_code_global(&tag_name),
                        },
                        None => self.atom_code_global(&tag_name),
                    };
                    let payload_node = match value_to_node(&items[1]) {
                        Some(n) => n,
                        None => {
                            return Some(Err(Refusal::new(
                                "4012",
                                "tuple payload has no emittable form".to_string(),
                            )))
                        }
                    };
                    let pv = match self.lower_expr(&payload_node, env, w, atoms, None)
                    {
                        Ok(v) => v,
                        Err(e) => return Some(Err(e)),
                    };
                    if !matches!(pv.ty, Ty::I64 | Ty::F64 | Ty::Bool | Ty::Atom) {
                        return Some(Err(Refusal::new(
                            "4012",
                            "tuple payload is not a scalar".to_string(),
                        )));
                    }
                    let ty = match type_of_value(&sv) {
                        Ok(t) => t,
                        Err(e) => return Some(Err(e)),
                    };
                    return Some(Ok(Val::new(
                        Code::Pair(tag_code.to_string(), pv.code.as_str().to_string()),
                        ty,
                        Some(sv),
                    )));
                }
            }
            return match value_to_node(&sv) {
                Some(n) => Some(self.lower_expr(&n, env, w, atoms, None)),
                None => Some(Err(Refusal::new(
                    "4012",
                    "BIF result has no emittable form".to_string(),
                ))),
            };
        }
        // Unqualified calls are erlang BIFs (auto-imported).
        let m = module.unwrap_or("erlang");
        let r = match (m, name) {
            ("erlang", "abs" | "round" | "trunc") => {
                self.lower_num_unary(name, args, env, w, atoms)
            }
            ("erlang", "min" | "max") => self.lower_min_max(name, args, env, w, atoms),
            ("erlang", "atom_to_list") => {
                self.lower_atom_to_list(args, env, w, atoms)
            }
            ("erlang", "integer_to_list") => {
                self.lower_integer_to_list(args, env, w, atoms)
            }
            ("erlang", "list_to_atom") => {
                self.lower_list_to_atom(args, env, w, atoms)
            }
            ("erlang", "tuple_size") => self.lower_tuple_size(args, env, w, atoms),
            ("erlang", "element") => self.lower_element(args, env, w, atoms),
            ("lists", "duplicate") => {
                self.lower_lists_duplicate(args, env, w, atoms)
            }
            ("lists", "keyfind") => Err(Refusal::new(
                "4012",
                "lists:keyfind/3 needs static arguments".to_string(),
            )),
            ("lists", "member") => self.lower_lists_member(args, env, w, atoms),
            ("lists", "seq") => self.lower_lists_seq(args, env, w, atoms),
            ("lists", "reverse") => self.lower_lists_reverse(args, env, w, atoms),
            ("string", "tokens") => Err(Refusal::new(
                "4012",
                "string:tokens/2 needs static arguments".to_string(),
            )),
            _ => unreachable!(),
        };
        Some(r)
    }

    /// Spill a scalar Val to a simple code string (a temp when the
    /// code is not a plain path).
    pub(crate) fn spill_scalar(&mut self, v: &Val, w: &mut Writer) -> String {
        let code = v.code.as_str().to_string();
        self.materialize(&code, w)
    }

    fn lower_num_unary(
        &mut self,
        name: &str,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        let t = match a.ty {
            Ty::I64 | Ty::F64 => a.ty.clone(),
            Ty::Unknown => {
                return Err(Refusal::new(
                    "4011",
                    format!("{}/1 argument type unknown", name),
                ))
            }
            _ => {
                return Err(Refusal::new(
                    "4012",
                    format!("{}/1 on non-number", name),
                ))
            }
        };
        let statik = a.statik.as_ref().and_then(|sv| apply_num_unary(name, sv));
        if name == "abs" {
            let x = self.spill_scalar(&a, w);
            let r = self.tmp();
            let zero = if t == Ty::F64 { "0.0" } else { "0" };
            w.w(&format!("let {} = {};", r, zero));
            w.open(&format!("if {} < {}", x, zero));
            w.w(&format!("{} = -{};", r, x));
            w.else_();
            w.w(&format!("{} = {};", r, x));
            w.close();
            return Ok(Val::new(Code::Str(r), t, statik));
        }
        // round / trunc on an integer is the identity.
        if t == Ty::I64 {
            return Ok(Val::new(a.code.clone(), Ty::I64, statik));
        }
        let x = self.spill_scalar(&a, w);
        let r = self.tmp();
        if name == "round" {
            // Half away from zero, then cast to i64.
            w.w(&format!("let {} = 0;", r));
            w.open(&format!("if {} >= 0.0", x));
            w.w(&format!("{} = ({} + 0.5) as i64;", r, x));
            w.else_();
            w.w(&format!("{} = ({} - 0.5) as i64;", r, x));
            w.close();
        } else {
            // trunc: Rust `as` cast truncates toward zero.
            w.w(&format!("let {} = {} as i64;", r, x));
        }
        Ok(Val::new(Code::Str(r), Ty::I64, statik))
    }

    fn lower_min_max(
        &mut self,
        name: &str,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        let b = self.lower_expr(&args[1], env, w, atoms, None)?;
        if !matches!(a.ty, Ty::I64 | Ty::F64) || a.ty != b.ty {
            return Err(Refusal::new(
                "4011",
                format!("{}/2 arguments must share a numeric type", name),
            ));
        }
        let t = a.ty.clone();
        let statik = match (&a.statik, &b.statik) {
            (Some(Value::Int(x)), Some(Value::Int(y))) => Some(Value::Int(if name == "min" {
                (*x).min(*y)
            } else {
                (*x).max(*y)
            })),
            (Some(Value::Float(x)), Some(Value::Float(y))) => {
                Some(Value::Float(if name == "min" {
                    x.min(*y)
                } else {
                    x.max(*y)
                }))
            }
            _ => None,
        };
        let x = self.spill_scalar(&a, w);
        let y = self.spill_scalar(&b, w);
        let r = self.tmp();
        w.w(&format!("let {} = {};", r, x));
        let cmp = if name == "min" { "<" } else { ">" };
        w.open(&format!("if {} {} {}", y, cmp, x));
        w.w(&format!("{} = {};", r, y));
        w.close();
        Ok(Val::new(Code::Str(r), t, statik))
    }

    fn lower_atom_to_list(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        match &a.statik {
            Some(Value::Atom(name)) => {
                let chars: Vec<Value> = name
                    .bytes()
                    .map(|b| Value::Int(b as i64))
                    .collect();
                let node = value_to_node(&Value::List(chars)).unwrap();
                self.lower_expr(&node, env, w, atoms, None)
            }
            Some(_) => Err(Refusal::new(
                "4012",
                "atom_to_list/1 on non-atom".to_string(),
            )),
            None => Err(Refusal::new(
                "4012",
                "atom_to_list/1 needs a static atom".to_string(),
            )),
        }
    }

    fn lower_integer_to_list(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        // Static argument (e.g. a var bound to a static int).
        if let Some(Value::Int(n)) = &a.statik {
            let chars: Vec<Value> = n
                .to_string()
                .bytes()
                .map(|b| Value::Int(b as i64))
                .collect();
            let node = value_to_node(&Value::List(chars)).unwrap();
            return self.lower_expr(&node, env, w, atoms, None);
        }
        if a.ty != Ty::I64 {
            return Err(Refusal::new(
                "4011",
                "integer_to_list/1 needs an integer argument".to_string(),
            ));
        }
        // Dynamic: extract decimal digits into a scratch array,
        // then reverse them into the output (with '-' first when
        // negative). i64::MIN is not handled (its negation
        // overflows); a static i64::MIN takes the static path.
        let x = self.spill_scalar(&a, w);
        let out = self.tmp();
        let n = self.tmp();
        let neg = self.tmp();
        let digits = self.tmp();
        let cnt = self.tmp();
        let len = self.tmp();
        let off = self.tmp();
        let j = self.tmp();
        w.w(&format!(
            "let {} = {};",
            out,
            crate::nest_pair::repeat_array("0", 20)
        ));
        w.w(&format!("let {} = {};", n, x));
        w.w(&format!("let {} = false;", neg));
        w.open(&format!("if {} < 0", n));
        w.w(&format!("{} = true;", neg));
        w.w(&format!("{} = -{};", n, n));
        w.close();
        w.w(&format!(
            "let {} = {};",
            digits,
            crate::nest_pair::repeat_array("0", 20)
        ));
        w.w(&format!("let {} = 0;", cnt));
        w.open(&format!("if {} == 0", n));
        w.w(&format!("{}[0] = 48;", digits));
        w.w(&format!("{} = 1;", cnt));
        w.else_();
        w.open(&format!("while {} > 0", n));
        w.w(&format!("{}[{}] = 48 + ({} % 10);", digits, cnt, n));
        w.w(&format!("{} = {} / 10;", n, n));
        w.w(&format!("{} = {} + 1;", cnt, cnt));
        w.close_nosemi();
        w.close();
        w.w(&format!("let {} = {};", len, cnt));
        w.w(&format!("let {} = 0;", off));
        w.open(&format!("if {}", neg));
        w.w(&format!("{}[0] = 45;", out));
        w.w(&format!("{} = {} + 1;", len, cnt));
        w.w(&format!("{} = 1;", off));
        w.close();
        w.w(&format!("let {} = 0;", j));
        w.open(&format!("while {} < {}", j, cnt));
        w.w(&format!(
            "{}[{} + {}] = {}[{} - 1 - {}];",
            out, j, off, digits, cnt, j
        ));
        w.w(&format!("{} = {} + 1;", j, j));
        w.close_nosemi();
        Ok(Val::new(
            Code::Pair(out, len),
            Ty::List(Box::new(Ty::I64), 20),
            None,
        ))
    }

    fn lower_list_to_atom(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        match &a.statik {
            Some(v) if is_char_list(v) => {
                let name: String = match v {
                    Value::List(items) => items
                        .iter()
                        .map(|x| match x {
                            Value::Int(n) => (*n as u8) as char,
                            _ => '?',
                        })
                        .collect(),
                    _ => unreachable!(),
                };
                // The atom name is static, so interning it in the
                // global atom table is correct.
                let code = self.atom_code_global(&name);
                Ok(Val::new(
                    Code::Str(code.to_string()),
                    Ty::Atom,
                    Some(Value::Atom(name)),
                ))
            }
            Some(_) => Err(Refusal::new(
                "4012",
                "list_to_atom/1 on non-char list".to_string(),
            )),
            None => Err(Refusal::new(
                "4012",
                "list_to_atom/1 needs a static char list".to_string(),
            )),
        }
    }

}
