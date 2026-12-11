//! G13 (K2) maps lowering (muse #26801 ruling A): a map is a
//! sorted `{K, V}` assoc-list, represented at runtime by a MapOut
//! out-struct `{vals: [Pair; CAP], n}` where Pair is a `{k, v}`
//! struct registered lazily per (key type, value type) — the same
//! out-struct shape G12 uses for list results, so `as_list_pair`
//! already understands it.
//!
//! Static-first: every maps:* call is evaluated by the tracer with
//! an env built from the current scope's static values. A dynamic
//! map — any argument without a static value — is refused 4012
//! loudly ("dynamic maps are not supported"); a static map
//! operation that fails for a real reason (missing key, float key,
//! non-tuple pair) keeps the evaluator's own refusal.
//!
//! Representation limits (one pair struct per map, documented in
//! RESULT-gate13): keys are atom / integer / string (stored as
//! Bytes); values are integer / float / bool / atom / string (as
//! Bytes) / nested map. Mixed key or value types in one map,
//! compound keys, tuple/list values, float keys and empty maps are
//! refused 4012. `maps:keys/1`, `maps:values/1` and `maps:to_list/1`
//! render through the static value. G15 (K3/K4): a string
//! key/value in those results is a list of char lists with a
//! nested-array form [[97], [107]] (uniform inner length
//! required); non-uniform char lists, tuple/list values and
//! mixed types are still refused 4012.

use esa_ast::ty::Ty;
use esa_ast::value::{render_erlang, type_of_value, Env};
use esa_ast::{Code, Node, Refusal, Val, Value};

use crate::expr::VEnv;
use crate::Writer;

use crate::Translator;

/// A pair-struct field type for a lowered map key/value type.
/// Atoms are stored as I64 (the atom code, as in the `tag`
/// struct); anything with no pair-struct form returns None.
pub(crate) fn map_field_ty(ty: &Ty) -> Option<Ty> {
    match ty {
        Ty::I64 => Some(Ty::I64),
        Ty::F64 => Some(Ty::F64),
        Ty::Bool => Some(Ty::Bool),
        Ty::Atom => Some(Ty::I64),
        Ty::Bytes => Some(Ty::Bytes),
        Ty::Struct(s) => Some(Ty::Struct(s.clone())),
        _ => None,
    }
}

/// A struct-name fragment for a pair-struct field type.
fn map_ty_name(ty: &Ty) -> Option<String> {
    match ty {
        Ty::I64 => Some("I64".to_string()),
        Ty::F64 => Some("F64".to_string()),
        Ty::Bool => Some("Bool".to_string()),
        Ty::Bytes => Some("Bytes".to_string()),
        Ty::Struct(s) => Some(s.clone()),
        _ => None,
    }
}

/// Pair struct name for a (key type, value type) pair.
pub(crate) fn pair_struct_name(kty: &Ty, vty: &Ty) -> Option<String> {
    Some(format!(
        "MapPair_{}_{}",
        map_ty_name(kty)?,
        map_ty_name(vty)?
    ))
}

/// MapOut struct name for a pair struct and a capacity (the
/// capacity is the pair count, so a map that gains or loses a pair
/// gets a different MapOut).
fn mapout_name(pair: &str, cap: usize) -> String {
    format!("MapOut_{}_{}", pair, cap)
}

/// Escape a string for an SLA string literal.
fn sla_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

/// True when the value is a char list (a string).
fn is_char_list(v: &Value) -> bool {
    match v {
        Value::List(items) => items
            .iter()
            .all(|x| matches!(x, Value::Int(n) if (0..=255).contains(n))),
        _ => false,
    }
}

/// A char list as a Rust string (printable chars only).
fn char_list_to_string(v: &Value) -> Option<String> {
    match v {
        Value::List(items) => {
            let mut s = String::new();
            for x in items {
                match x {
                    Value::Int(n) if (0..=255).contains(n) => {
                        s.push((*n as u8) as char)
                    }
                    _ => return None,
                }
            }
            Some(s)
        }
        _ => None,
    }
}

impl Translator {
    /// True when the Ty is a MapOut out-struct (a map value).
    pub(crate) fn is_map_out_ty(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Struct(s) => s.starts_with("MapOut_"),
            _ => false,
        }
    }

    /// Build an evaluator env from the current scope's static
    /// values (the emitter's static tries otherwise use an empty
    /// env, which cannot see variables bound to literal maps).
    fn venv_env(env: &VEnv) -> Env {
        let mut e = Env::new();
        for (k, v) in env {
            if let Some(sv) = &v.statik {
                e.insert(k.clone(), sv.clone());
            }
        }
        e
    }

    /// Register (idempotently) the pair struct for a (key type,
    /// value type) pair and return its name.
    pub(crate) fn map_pair_struct(&mut self, kty: &Ty, vty: &Ty) -> Result<String, Refusal> {
        let name = match pair_struct_name(kty, vty) {
            Some(n) => n,
            None => {
                return Err(Refusal::new(
                    "4012",
                    format!(
                        "map key/value type {:?}/{:?} has no pair struct",
                        kty, vty
                    ),
                ));
            }
        };
        self.add_struct(
            &name,
            vec![
                ("k".to_string(), kty.clone()),
                ("v".to_string(), vty.clone()),
            ],
        )?;
        Ok(name)
    }

    /// Register (idempotently) the MapOut struct for a pair struct
    /// and a capacity and return its name.
    pub(crate) fn map_out_struct(&mut self, pair: &str, cap: usize) -> Result<String, Refusal> {
        let name = mapout_name(pair, cap);
        self.add_struct(
            &name,
            vec![
                (
                    "vals".to_string(),
                    Ty::List(Box::new(Ty::Struct(pair.to_string())), cap),
                ),
                ("n".to_string(), Ty::I64),
            ],
        )?;
        Ok(name)
    }

    /// The pair struct (name, key type, value type) of a MapOut
    /// value, from its struct definition.
    pub(crate) fn map_pair_of(&self, v: &Val) -> Result<(String, Ty, Ty), Refusal> {
        let sname = match &v.ty {
            Ty::Struct(s) => s.clone(),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "map operation on non-map value".to_string(),
                ));
            }
        };
        let fields = self.struct_fields(&sname)?;
        let pair_name = match &fields[0].1 {
            Ty::List(e, _) => match &**e {
                Ty::Struct(p) => p.clone(),
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "map operation on non-map value".to_string(),
                    ));
                }
            },
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "map operation on non-map value".to_string(),
                ));
            }
        };
        let pfields = self.struct_fields(&pair_name)?;
        Ok((pair_name, pfields[0].1.clone(), pfields[1].1.clone()))
    }

    /// Emit `bytes_from_str` for a static string (a char list or a
    /// Bytes value) and return the Bytes code. Non-printable strings
    /// are refused 4012. G16 (K2): the refusal message distinguishes
    /// the value shape — a char list with control characters is not
    /// a "string" in the caller's eyes (e.g. the list value [1,2]),
    /// so it is reported as a char list, not as a non-printable
    /// string; a Bytes value keeps the string message.
    pub(crate) fn bytes_from_static(&mut self, v: &Value, w: &mut Writer) -> Result<String, Refusal> {
        let (s, from_char_list) = match v {
            Value::Bytes(bs) => match std::str::from_utf8(bs) {
                Ok(s) => (s.to_string(), false),
                Err(_) => {
                    return Err(Refusal::new(
                        "4012",
                        "non-UTF-8 binary as map key/value".to_string(),
                    ));
                }
            },
            _ => match char_list_to_string(v) {
                Some(s) => (s, true),
                None => {
                    return Err(Refusal::new(
                        "4012",
                        "non-string value as map key/value".to_string(),
                    ));
                }
            },
        };
        if !s.chars().all(|c| (32..=126).contains(&(c as u32))) {
            return Err(Refusal::new(
                "4012",
                if from_char_list {
                    "char list with non-printable characters as map key/value"
                        .to_string()
                } else {
                    "non-printable string as map key/value".to_string()
                },
            ));
        }
        let src = self.tmp();
        w.w(&format!("let {} = format(\"{}\");", src, sla_escape(&s)));
        let nb = self.tmp();
        w.w(&format!("let {} = bytes_from_str(&{});", nb, src));
        Ok(nb)
    }

    /// Lower one map key/value node to (pair-struct field type,
    /// code, static value). String literals (and variables holding
    /// a static string) become Bytes via bytes_from_str; atoms
    /// become I64 (the atom code); nested maps keep their MapOut
    /// struct type; anything else must be a plain scalar.
    pub(crate) fn lower_map_kv(
        &mut self,
        node: &Node,
        is_key: bool,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        eenv: &Env,
    ) -> Result<(Ty, String, Value), Refusal> {
        let what = if is_key { "key" } else { "value" };
        if let Node::Str(s) = node {
            let sv = Value::List(s.chars().map(|c| Value::Int(c as i64)).collect());
            let code = self.bytes_from_static(&sv, w)?;
            return Ok((Ty::Bytes, code, sv));
        }
        if let Node::BinStr(s) = node {
            let sv = Value::Bytes(s.as_bytes().to_vec());
            let code = self.bytes_from_static(&sv, w)?;
            return Ok((Ty::Bytes, code, sv));
        }
        let mut eenv2 = eenv.clone();
        let sv = match self.ev.ev(node, &mut eenv2) {
            Ok(v) => v,
            Err(_) => {
                return Err(Refusal::new(
                    "4012",
                    format!(
                        "maps: dynamic map {} (no static value)",
                        what
                    ),
                ));
            }
        };
        let v = self.lower_expr(node, env, w, atoms, None)?;
        // A string (char list, or a binary literal evaluating to
        // Bytes) is stored as Bytes (G20: <<"a">> keys).
        if matches!(v.ty, Ty::List(..)) && (is_char_list(&sv) || matches!(sv, Value::Bytes(_))) {
            let code = self.bytes_from_static(&sv, w)?;
            return Ok((Ty::Bytes, code, sv));
        }
        if matches!(v.ty, Ty::List(..) | Ty::TupleVal(..) | Ty::Res | Ty::Dual) {
            return Err(Refusal::new(
                "4012",
                if is_key {
                    "compound map keys are not supported (only atom/integer/string keys)"
                        .to_string()
                } else {
                    "tuple/list map values are not supported".to_string()
                },
            ));
        }
        if let Ty::Struct(_) = &v.ty {
            if !self.is_map_out_ty(&v.ty) {
                return Err(Refusal::new(
                    "4012",
                    format!("struct map {} not supported", what),
                ));
            }
        }
        let fty = match map_field_ty(&v.ty) {
            Some(t) => t,
            None => {
                return Err(Refusal::new(
                    "4012",
                    format!("map {} type {:?} not supported", what, v.ty),
                ));
            }
        };
        let code = self.materialize(v.code.as_str(), w);
        Ok((fty, code, sv))
    }
}

impl Translator {
    /// Evaluate a maps:* call with an env built from the current
    /// scope's static values. A real map-operation failure keeps
    /// the evaluator's refusal (all ev_maps_call messages start
    /// with "maps:"); anything else means the map is dynamic.
    fn map_static(&mut self, node: &Node, name: &str, env: &VEnv) -> Result<Value, Refusal> {
        let mut eenv = Self::venv_env(env);
        match self.ev.ev(node, &mut eenv) {
            Ok(v) => Ok(v),
            Err(esa_eval::EvalErr::Ref(r)) if r.msg.starts_with("maps:") => Err(r),
            Err(_) => Err(Refusal::new(
                "4012",
                format!(
                    "maps:{} requires a statically known map (dynamic maps are not supported)",
                    name
                ),
            )),
        }
    }

    /// Render a static (non-map) value as a Val: scalars, a char
    /// list, a list of int/atom/Bytes scalars, and binaries via
    /// bytes_from_str. A nested map or a non-char list is refused
    /// 4012 (the caller handles nested maps through the pair field).
    pub(crate) fn render_static_value(
        &mut self,
        sv: &Value,
        _env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        match sv {
            Value::Int(n) => Ok(Val::new(
                Code::Str(n.to_string()),
                Ty::I64,
                Some(sv.clone()),
            )),
            Value::Float(f) => Ok(Val::new(
                Code::Str(esa_ast::ty::float_lit(*f)),
                Ty::F64,
                Some(sv.clone()),
            )),
            Value::Atom(a) if a == "true" || a == "false" => Ok(Val::new(
                Code::Str(a.clone()),
                Ty::Bool,
                Some(sv.clone()),
            )),
            Value::Atom(a) => {
                let code = match atoms {
                    Some(table) => match table.iter().find(|(n, _)| n == a) {
                        Some((_, c)) => *c,
                        None => self.atom_code_global(a),
                    },
                    None => self.atom_code_global(a),
                };
                Ok(Val::new(
                    Code::Str(code.to_string()),
                    Ty::Atom,
                    Some(sv.clone()),
                ))
            }
            Value::Bytes(_) => {
                let code = self.bytes_from_static(sv, w)?;
                Ok(Val::new(Code::Str(code), Ty::Bytes, Some(sv.clone())))
            }
            Value::List(items) => {
                if is_char_list(sv) {
                    let parts: Vec<String> = items
                        .iter()
                        .map(|x| match x {
                            Value::Int(n) => n.to_string(),
                            _ => unreachable!(),
                        })
                        .collect();
                    let n = items.len();
                    return Ok(Val::new(
                        Code::Pair(if items.is_empty() { "[0; 0]".to_string() } else { format!("[{}]", parts.join(", ")) }, n.to_string()),
                        Ty::List(Box::new(Ty::I64), n),
                        Some(sv.clone()),
                    ));
                }
                // A list of char lists (the maps:keys/values
                // result on string keys/values): the evaluator
                // stores map string keys as char lists — only the
                // pair-struct layer converts them to Bytes — so
                // the result is a list of char lists, not Bytes.
                // It has a nested-array form [[97], [107]]; the
                // element type comes from type_of_value, and the
                // inner lists must share one length (join_types
                // silently takes the max, so non-uniform lengths
                // are refused here rather than mistyped).
                if !items.is_empty() && items.iter().all(|x| is_char_list(x)) {
                    let inner_len = match &items[0] {
                        Value::List(cs) => cs.len(),
                        _ => unreachable!(),
                    };
                    if items.iter().any(|x| match x {
                        Value::List(cs) => cs.len() != inner_len,
                        _ => true,
                    }) {
                        return Err(Refusal::new(
                            "4012",
                            "maps: non-uniform string lengths in keys/values result"
                                .to_string(),
                        ));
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
                    let ty = type_of_value(sv)?;
                    let n = items.len();
                    return Ok(Val::new(
                        Code::Pair(format!("[{}]", parts.join(", ")), n.to_string()),
                        ty,
                        Some(sv.clone()),
                    ));
                }
                // A list of int/atom/Bytes scalars (keys/values
                // results): atoms are stored as their codes, so the
                // element type is I64; string (Bytes) elements are
                // emitted through bytes_from_str, so the element
                // type is Bytes. Anything else has no array form.
                let mut parts: Vec<String> = Vec::new();
                let mut is_float = false;
                let mut is_bool = false;
                let mut is_bytes = false;
                for it in items {
                    match it {
                        Value::Int(n) => parts.push(n.to_string()),
                        Value::Float(f) => {
                            parts.push(esa_ast::ty::float_lit(*f));
                            is_float = true;
                        }
                        Value::Atom(a) if a == "true" || a == "false" => {
                            parts.push(a.clone());
                            is_bool = true;
                        }
                        Value::Atom(a) => {
                            let code = match atoms {
                                Some(table) => {
                                    match table.iter().find(|(n, _)| n == a) {
                                        Some((_, c)) => *c,
                                        None => self.atom_code_global(a),
                                    }
                                }
                                None => self.atom_code_global(a),
                            };
                            parts.push(code.to_string());
                        }
                        // G15 (K3): a string key/value is a Bytes
                        // element; bytes_from_str gives it a runtime
                        // temp, so the list has a Bytes array form.
                        Value::Bytes(_) => {
                            let code = self.bytes_from_static(it, w)?;
                            parts.push(code);
                            is_bytes = true;
                        }
                        _ => {
                            return Err(Refusal::new(
                                "4012",
                                "maps: non-scalar in keys/values result".to_string(),
                            ));
                        }
                    }
                }
                if (is_float && !parts.is_empty() && items.iter().any(|x| matches!(x, Value::Int(_)))) || is_bool && items.iter().any(|x| !matches!(x, Value::Atom(a) if a == "true" || a == "false")) || is_bytes && items.iter().any(|x| !matches!(x, Value::Bytes(_))) {
                    return Err(Refusal::new(
                        "4012",
                        "maps: mixed types in keys/values result".to_string(),
                    ));
                }
                let et = if is_float {
                    Ty::F64
                } else if is_bool {
                    Ty::Bool
                } else if is_bytes {
                    Ty::Bytes
                } else {
                    Ty::I64
                };
                let n = items.len();
                Ok(Val::new(
                    Code::Pair(format!("[{}]", parts.join(", ")), n.to_string()),
                    Ty::List(Box::new(et), n),
                    Some(sv.clone()),
                ))
            }
            _ => Err(Refusal::new(
                "4012",
                "maps: value has no emittable form".to_string(),
            )),
        }
    }

    /// Lower a maps:* remote call (static-first; see the module
    /// docs). Called from lower_expr before the generic 4010.
    pub(crate) fn lower_maps_call(
        &mut self,
        node: &Node,
        name: &str,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let known = matches!(
            (name, args.len()),
            ("from_list", 1)
                | ("get", 2)
                | ("get", 3)
                | ("put", 3)
                | ("update", 3)
                | ("remove", 2)
                | ("size", 1)
                | ("keys", 1)
                | ("values", 1)
                | ("to_list", 1)
                | ("is_key", 2)
        );
        if !known {
            return Err(Refusal::new(
                "4010",
                format!("unsupported remote call maps:{}/{}", name, args.len()),
            ));
        }
        let eenv = Self::venv_env(env);
        // G18 (K1): a maps call on a runtime map has no static value.
        let sv = match self.map_static(node, name, env) {
            Ok(v) => v,
            Err(e) => return self.maps_rt(name, args, env, w, atoms, e),
        };
        match (name, args.len()) {
            ("from_list", 1) => {
                self.lower_maps_from_list(&args[0], &sv, env, w, atoms, &eenv)
            }
            ("put", 3) | ("update", 3) => self.lower_maps_put_update(
                name, &args[0], &args[1], &args[2], &sv, env, w, atoms, &eenv,
            ),
            ("remove", 2) => {
                self.lower_maps_remove(&args[0], &args[1], &sv, env, w, atoms, &eenv)
            }
            ("get", 2) => {
                self.lower_maps_get(&args[0], &args[1], &sv, false, None, env, w, atoms, &eenv)
            }
            ("get", 3) => {
                self.lower_maps_get(&args[0], &args[1], &sv, true, Some(&args[2]), env, w, atoms, &eenv)
            }
            ("size", 1) => self.render_static_value(&sv, env, w, atoms),
            ("keys", 1) | ("values", 1) => {
                self.lower_maps_keys_values(name, &sv, env, w, atoms)
            }
            ("to_list", 1) => self.lower_maps_to_list(&args[0], &sv, env, w, atoms),
            ("is_key", 2) => self.render_static_value(&sv, env, w, atoms),
            _ => unreachable!(),
        }
    }


    /// Render a map value for ~p: `#{K => V, ...}` from the static
    /// pair list (the runtime MapOut is never indexed for printing).
    /// Called from render_static. A nested map value recurses; a
    /// string key or value goes through render_erlang.
    pub(crate) fn render_map_value(
        &mut self,
        v: &Val,
        static_v: &Value,
        node: &Node,
        _env: &mut VEnv,
        w: &mut Writer,
        _info: &esa_ast::FnInfo,
    ) -> Result<(String, Vec<String>), Refusal> {
        let pairs = match static_v {
            Value::Map(items) => items.clone(),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "map print on non-map value".to_string(),
                ));
            }
        };
        let (pair_name, _, _) = self.map_pair_of(v)?;
        let frag = self.render_map_erlang(&pairs, &pair_name)?;
        // The fragment is embedded in a println string literal:
        // escape it (a string key/value renders with quotes).
        let esc = frag.replace('\\', "\\\\").replace('"', "\\\"");
        if matches!(node, Node::Call { .. }) {
            if let Code::Str(code) = &v.code {
                let tmp = self.tmp();
                w.w(&format!("let {} = {};", tmp, code));
            }
        }
        Ok((esc, Vec::new()))
    }

    /// Render the `#{K => V, ...}` fragment for a static pair list.
    fn render_map_erlang(
        &mut self,
        pairs: &[Value],
        pair_name: &str,
    ) -> Result<String, Refusal> {
        let pfields = self.struct_fields(pair_name)?;
        let vty = pfields[1].1.clone();
        let mut parts: Vec<String> = Vec::new();
        for p in pairs {
            let (k, val) = match p {
                Value::Tuple(t) if t.len() == 2 => (&t[0], &t[1]),
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "map print on bad pair".to_string(),
                    ));
                }
            };
            let ks = render_erlang(k)?;
            let vs = if self.is_map_out_ty(&vty) {
                let nested_pairs = match val {
                    Value::Map(items) => items.clone(),
                    _ => {
                        return Err(Refusal::new(
                            "4012",
                            "map print on bad nested map".to_string(),
                        ));
                    }
                };
                let nested_pair = match &vty {
                    Ty::Struct(s) => self.map_pair_name_of(s)?,
                    _ => unreachable!(),
                };
                self.render_map_erlang(&nested_pairs, &nested_pair)?
            } else {
                render_erlang(val)?
            };
            parts.push(format!("{} => {}", ks, vs));
        }
        Ok(format!("#{{{}}}", parts.join(",")))
    }

    /// The pair struct name of a MapOut struct, from its definition.
    fn map_pair_name_of(&self, mapout: &str) -> Result<String, Refusal> {
        let fields = self.struct_fields(mapout)?;
        match &fields[0].1 {
            Ty::List(e, _) => match &**e {
                Ty::Struct(p) => Ok(p.clone()),
                _ => Err(Refusal::new(
                    "4012",
                    "map print on bad nested map".to_string(),
                )),
            },
            _ => Err(Refusal::new(
                "4012",
                "map print on bad nested map".to_string(),
            )),
        }
    }
}
