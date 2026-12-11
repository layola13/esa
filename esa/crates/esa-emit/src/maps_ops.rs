//! maps:* operation lowerings (split out of maps.rs, G13 K2).
//! from_list/put/update/remove/get/keys/values/to_list — each
//! rebuilds the sorted assoc-list from the static value; the
//! static-first core (map_static, render_static_value, the
//! MapOut/pair struct registry) stays in maps.rs.

use esa_ast::ty::Ty;
use esa_ast::value::Env;
use esa_ast::{Code, Node, Refusal, Val, Value};
use crate::expr::VEnv;
use crate::Writer;
use crate::Translator;
use esa_eval::maps::term_cmp;
use std::cmp::Ordering;

impl Translator {
    /// maps:from_list/1: the argument must be a literal list of
    /// {K, V} tuples. Each key/value is evaluated, the pairs are
    /// sorted by key term order (stable) and deduplicated (later
    /// wins) — the same order the evaluator produces — then each
    /// surviving pair is lowered for its field type and code.
    pub(crate) fn lower_maps_from_list(
        &mut self,
        arg: &Node,
        sv: &Value,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        eenv: &Env,
    ) -> Result<Val, Refusal> {
        let items = match arg {
            Node::List { items, tail: None } => items,
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "maps:from_list/1 needs a literal list of {K, V} tuples".to_string(),
                ));
            }
        };
        let mut pairs: Vec<(Value, Value, Node, Node)> = Vec::new();
        for it in items {
            let (k, v) = match it {
                Node::Tuple(tv) if tv.len() == 2 => (&tv[0], &tv[1]),
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "maps:from_list/1 needs a list of {K, V} tuples".to_string(),
                    ));
                }
            };
            let mut e2 = eenv.clone();
            let kv = self.ev.ev(k, &mut e2).map_err(|_| {
                Refusal::new("4012", "maps: dynamic map key (no static value)".to_string())
            })?;
            let mut e2 = eenv.clone();
            let vv = self.ev.ev(v, &mut e2).map_err(|_| {
                Refusal::new(
                    "4012",
                    "maps: dynamic map value (no static value)".to_string(),
                )
            })?;
            if matches!(kv, Value::Float(_)) {
                return Err(Refusal::new(
                    "4012",
                    "maps: float map keys are not supported (no float-key semantics)"
                        .to_string(),
                ));
            }
            pairs.push((kv, vv, k.clone(), v.clone()));
        }
        pairs.sort_by(|a, b| term_cmp(&a.0, &b.0));
        let mut dedup: Vec<(Value, Value, Node, Node)> = Vec::new();
        for p in pairs {
            if let Some(last) = dedup.last_mut() {
                if term_cmp(&last.0, &p.0) == Ordering::Equal {
                    *last = p;
                    continue;
                }
            }
            dedup.push(p);
        }
        if dedup.is_empty() {
            // G14 (C9): an empty map is a canonical zero-capacity
            // MapOut with the (I64, I64) pair struct (atom keys and
            // integer values — the neutral pair). maps:size is 0.
            // A later maps:put must match this pair type (atom key,
            // integer value) or it refuses 4012, as with any map.
            // G50 (A): the empty array literal `vals: []` is rejected
            // by sa's type checker ("Cannot infer empty array literal
            // type"), so emit the zero-length repeat form with a
            // struct-value literal instead (a bare type name is not
            // a value: `[MapPair_I64_I64; 0]` fails UndefinedVariable).
            let pair_name = self.map_pair_struct(&Ty::I64, &Ty::I64)?;
            let mapout = self.map_out_struct(&pair_name, 0)?;
            let code = format!(
                "{} {{ vals: [{} {{ k: 0, v: 0}}; 0], n: 0 }}",
                mapout, pair_name
            );
            return Ok(Val::new(
                Code::Str(code),
                Ty::Struct(mapout),
                Some(sv.clone()),
            ));
        }
        let mut kty: Option<Ty> = None;
        let mut vty: Option<Ty> = None;
        let mut codes: Vec<(String, String)> = Vec::new();
        for (_, _, kn, vn) in &dedup {
            let (kt, kc, _) = self.lower_map_kv(kn, true, env, w, atoms, eenv)?;
            let (vt, vc, _) = self.lower_map_kv(vn, false, env, w, atoms, eenv)?;
            match (&kty, &vty) {
                (None, None) => {
                    kty = Some(kt);
                    vty = Some(vt);
                }
                (Some(a), Some(b)) if *a == kt && *b == vt => {}
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "maps: mixed key/value types in one map (one pair struct per map)"
                            .to_string(),
                    ));
                }
            }
            codes.push((kc, vc));
        }
        let (kty, vty) = (kty.unwrap(), vty.unwrap());
        let pair_name = self.map_pair_struct(&kty, &vty)?;
        let cap = codes.len();
        let mapout = self.map_out_struct(&pair_name, cap)?;
        let parts: Vec<String> = codes
            .iter()
            .map(|(k, v)| format!("{} {{ k: {}, v: {} }}", pair_name, k, v))
            .collect();
        let code = format!("{} {{ vals: [{}], n: {} }}", mapout, parts.join(", "), cap);
        Ok(Val::new(
            Code::Str(code),
            Ty::Struct(mapout),
            Some(sv.clone()),
        ))
    }

    /// maps:put/3 and maps:update/3: rebuild the map from the
    /// original map's pair fields, replacing (or adding) one pair.
    /// The result pairs come from the tracer's static value, so the
    /// order matches the sorted map.
    pub(crate) fn lower_maps_put_update(
        &mut self,
        name: &str,
        k_node: &Node,
        v_node: &Node,
        m_node: &Node,
        sv: &Value,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        eenv: &Env,
    ) -> Result<Val, Refusal> {
        let orig = self.lower_expr(m_node, env, w, atoms, None)?;
        if !self.is_map_out_ty(&orig.ty) {
            return Err(Refusal::new(
                "4012",
                format!("maps:{}/3 on non-map", name),
            ));
        }
        let orig_pairs = match &orig.statik {
            Some(Value::Map(items)) => items.clone(),
            _ => {
                // G18 (K1): the map value came from a call — no
                // static pairs on the Val. Rebuild it at runtime.
                if self.is_map_out_ty(&orig.ty) {
                    return self.lower_maps_runtime_put(
                        name, k_node, v_node, &orig, env, w, atoms,
                    );
                }
                return Err(Refusal::new(
                    "4012",
                    format!(
                        "maps:{} requires a statically known map (dynamic maps are not supported)",
                        name
                    ),
                ));
            }
        };
        let (pair_name, kty, vty) = self.map_pair_of(&orig)?;
        let (nkt, nkc, _) = self.lower_map_kv(k_node, true, env, w, atoms, eenv)?;
        let (nvt, nvc, _) = self.lower_map_kv(v_node, false, env, w, atoms, eenv)?;
        if nkt != kty || nvt != vty {
            return Err(Refusal::new(
                "4012",
                format!(
                    "maps:{} key/value type does not match the map's key/value type",
                    name
                ),
            ));
        }
        let orig_tmp = self.materialize(orig.code.as_str(), w);
        let result_pairs = match sv {
            Value::Map(items) => items.clone(),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "maps: bad map result".to_string(),
                ));
            }
        };
        let mut codes: Vec<(String, String)> = Vec::new();
        for rp in &result_pairs {
            let (rk, rv) = match rp {
                Value::Tuple(p) if p.len() == 2 => (&p[0], &p[1]),
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "maps: bad map result".to_string(),
                    ));
                }
            };
            let mut idx: Option<usize> = None;
            for (i, op) in orig_pairs.iter().enumerate() {
                if let Value::Tuple(p) = op {
                    if term_cmp(&p[0], rk) == Ordering::Equal {
                        idx = Some(i);
                        break;
                    }
                }
            }
            match idx {
                Some(i) => {
                    let oc = format!("{}.vals[{}].k", orig_tmp, i);
                    let ov = match &orig_pairs[i] {
                        Value::Tuple(p) => &p[1],
                        _ => unreachable!(),
                    };
                    if *ov == *rv {
                        codes.push((oc, format!("{}.vals[{}].v", orig_tmp, i)));
                    } else {
                        codes.push((oc, nvc.clone()));
                    }
                }
                None => {
                    codes.push((nkc.clone(), nvc.clone()));
                }
            }
        }
        let cap = codes.len();
        let mapout = self.map_out_struct(&pair_name, cap)?;
        let parts: Vec<String> = codes
            .iter()
            .map(|(k, v)| format!("{} {{ k: {}, v: {} }}", pair_name, k, v))
            .collect();
        let code = format!("{} {{ vals: [{}], n: {} }}", mapout, parts.join(", "), cap);
        Ok(Val::new(
            Code::Str(code),
            Ty::Struct(mapout),
            Some(sv.clone()),
        ))
    }

    /// maps:remove/2: rebuild the map from the original map's pair
    /// fields, dropping one pair (a missing key rebuilds the same
    /// map — remove is a no-op there, as in Erlang).
    pub(crate) fn lower_maps_remove(
        &mut self,
        k_node: &Node,
        m_node: &Node,
        sv: &Value,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        eenv: &Env,
    ) -> Result<Val, Refusal> {
        let orig = self.lower_expr(m_node, env, w, atoms, None)?;
        if !self.is_map_out_ty(&orig.ty) {
            return Err(Refusal::new(
                "4012",
                "maps:remove/2 on non-map".to_string(),
            ));
        }
        let orig_pairs = match &orig.statik {
            Some(Value::Map(items)) => items.clone(),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "maps:remove/2 requires a statically known map (dynamic maps are not supported)"
                        .to_string(),
                ));
            }
        };
        let (pair_name, _, _) = self.map_pair_of(&orig)?;
        let mut e2 = eenv.clone();
        let _ = self.ev.ev(k_node, &mut e2).map_err(|_| {
            Refusal::new("4012", "maps: dynamic map key (no static value)".to_string())
        })?;
        let orig_tmp = self.materialize(orig.code.as_str(), w);
        let result_pairs = match sv {
            Value::Map(items) => items.clone(),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "maps: bad map result".to_string(),
                ));
            }
        };
        let mut codes: Vec<(String, String)> = Vec::new();
        for rp in &result_pairs {
            let rk = match rp {
                Value::Tuple(p) if p.len() == 2 => &p[0],
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "maps: bad map result".to_string(),
                    ));
                }
            };
            let mut idx: Option<usize> = None;
            for (i, op) in orig_pairs.iter().enumerate() {
                if let Value::Tuple(p) = op {
                    if term_cmp(&p[0], rk) == Ordering::Equal {
                        idx = Some(i);
                        break;
                    }
                }
            }
            let i = match idx {
                Some(i) => i,
                None => {
                    return Err(Refusal::new(
                        "4012",
                        "maps: remove result key not in original map".to_string(),
                    ));
                }
            };
            codes.push((
                format!("{}.vals[{}].k", orig_tmp, i),
                format!("{}.vals[{}].v", orig_tmp, i),
            ));
        }
        let cap = codes.len();
        let mapout = self.map_out_struct(&pair_name, cap)?;
        let parts: Vec<String> = codes
            .iter()
            .map(|(k, v)| format!("{} {{ k: {}, v: {} }}", pair_name, k, v))
            .collect();
        let code = format!("{} {{ vals: [{}], n: {} }}", mapout, parts.join(", "), cap);
        Ok(Val::new(
            Code::Str(code),
            Ty::Struct(mapout),
            Some(sv.clone()),
        ))
    }

    /// maps:get/2 and maps:get/3: a nested map result is the pair's
    /// v field (a MapOut value); anything else is rendered from
    /// the tracer's static result. A missing key under get/3 yields
    /// the default (the tracer already returned it); under get/2
    /// the tracer already refused.
    pub(crate) fn lower_maps_get(
        &mut self,
        k_node: &Node,
        m_node: &Node,
        sv: &Value,
        has_default: bool,
        default_node: Option<&Node>,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        eenv: &Env,
    ) -> Result<Val, Refusal> {
        let orig = self.lower_expr(m_node, env, w, atoms, None)?;
        if !self.is_map_out_ty(&orig.ty) {
            return Err(Refusal::new(
                "4012",
                "maps:get on non-map".to_string(),
            ));
        }
        let orig_pairs = match &orig.statik {
            Some(Value::Map(items)) => items.clone(),
            _ => {
                // G18 (K1): the map value came from a call (e.g.
                // maps:get(a, mk())) — its static pairs are not on
                // the Val, but the call's static result `sv` is
                // already known. A scalar result renders straight
                // from `sv`; a nested-map result needs the runtime
                // search (see maps_rt.rs).
                if self.is_map_out_ty(&orig.ty) {
                    let (_, _, vty) = self.map_pair_of(&orig)?;
                    if self.is_map_out_ty(&vty) {
                        return self.lower_maps_runtime_get(
                            k_node, &orig, default_node, env, w, atoms,
                        );
                    }
                    return self.render_static_value(sv, env, w, atoms);
                }
                return Err(Refusal::new(
                    "4012",
                    "maps:get requires a statically known map (dynamic maps are not supported)"
                        .to_string(),
                ));
            }
        };
        let mut e2 = eenv.clone();
        let kval = self.ev.ev(k_node, &mut e2).map_err(|_| {
            Refusal::new("4012", "maps: dynamic map key (no static value)".to_string())
        })?;
        let (_, _, vty) = self.map_pair_of(&orig)?;
        let mut idx: Option<usize> = None;
        for (i, op) in orig_pairs.iter().enumerate() {
            if let Value::Tuple(p) = op {
                if term_cmp(&p[0], &kval) == Ordering::Equal {
                    idx = Some(i);
                    break;
                }
            }
        }
        match idx {
            Some(i) => {
                if self.is_map_out_ty(&vty) {
                    let orig_tmp = self.materialize(orig.code.as_str(), w);
                    let nested_pairs = match &orig_pairs[i] {
                        Value::Tuple(p) => p[1].clone(),
                        _ => unreachable!(),
                    };
                    Ok(Val::new(
                        Code::Str(format!("{}.vals[{}].v", orig_tmp, i)),
                        vty,
                        Some(nested_pairs),
                    ))
                } else {
                    self.render_static_value(sv, env, w, atoms)
                }
            }
            None => {
                if has_default {
                    self.render_static_value(sv, env, w, atoms)
                } else {
                    Err(Refusal::new(
                        "4012",
                        "maps:get/2 key not present".to_string(),
                    ))
                }
            }
        }
    }

    /// maps:keys/1 and maps:values/1: the result is a static list
    /// of scalars, rendered through the literal machinery. G15
    /// (K3): string keys/values arrive as char lists (the
    /// evaluator stores map string keys as char lists) and now
    /// have a nested-array form [[97], [107]] in
    /// render_static_value (uniform inner length required);
    /// genuine Bytes elements (binary keys) keep the Bytes array
    /// form. A list of tuples or of non-uniform char lists still
    /// has no runtime array form and is refused here.
    pub(crate) fn lower_maps_keys_values(
        &mut self,
        name: &str,
        sv: &Value,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        match self.render_static_value(sv, env, w, atoms) {
            Ok(v) => Ok(v),
            Err(_) => Err(Refusal::new(
                "4012",
                format!(
                    "maps:{} result has no emittable form (string keys/values in the result)",
                    name
                ),
            )),
        }
    }

    /// maps:to_list/1: the result is a list whose elements are the
    /// map's pair structs — the MapOut's own vals array, with the
    /// map's length. Printing goes through the static value (a list
    /// of tuples renders from the static value, never by indexing
    /// the array).
    pub(crate) fn lower_maps_to_list(
        &mut self,
        m_node: &Node,
        sv: &Value,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let orig = self.lower_expr(m_node, env, w, atoms, None)?;
        if !self.is_map_out_ty(&orig.ty) {
            return Err(Refusal::new(
                "4012",
                "maps:to_list/1 on non-map".to_string(),
            ));
        }
        let (pair_name, _, _) = self.map_pair_of(&orig)?;
        let cap = match sv {
            Value::List(items) => items.len(),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "maps: bad map result".to_string(),
                ));
            }
        };
        let orig_tmp = self.materialize(orig.code.as_str(), w);
        Ok(Val::new(
            Code::Pair(
                format!("{}.vals", orig_tmp),
                format!("{}.n", orig_tmp),
            ),
            Ty::List(Box::new(Ty::Struct(pair_name)), cap),
            Some(sv.clone()),
        ))
    }

    /// G52 (E): `==` / `/=` / `=:=` / `=/=` on two maps. A MapOut
    /// struct has no `==` form in .sla — emitting struct `==` makes
    /// sa-test fail with TypeMismatch (m_map_cmp: the @test replay
    /// asserts the struct comparison). Compare field-wise instead:
    /// the counts, then each live pair's key and value (pairs are
    /// stored sorted by key, so element-wise comparison decides
    /// equality). Key/value comparison reuses list_elem_cmp (scalar
    /// coerce, atom codes, bytes_eq). Ordering operators refuse
    /// 4012 (no map ordering in this subset). A map against a
    /// non-map is folded by Erlang term order (never equal).
    pub(crate) fn lower_map_comparison(
        &mut self,
        op: &str,
        l: &Val,
        r: &Val,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        let is_eq = matches!(op, "==" | "=:=" | "=:= " | "=:");
        let is_ne = matches!(op, "/=" | "=/=");
        if !is_eq && !is_ne {
            return Err(Refusal::new(
                "4012",
                "map ordering comparison not supported".to_string(),
            ));
        }
        // Mixed map/non-map: never equal (Erlang term order).
        if !self.is_map_out_ty(&l.ty) || !self.is_map_out_ty(&r.ty) {
            let c = if is_eq { "false" } else { "true" };
            return Ok(Val::new(Code::Str(c.to_string()), Ty::Bool, None));
        }
        let (lkty, lvty) = self.map_pair_tys(&l.ty)?;
        let (rkty, rvty) = self.map_pair_tys(&r.ty)?;
        let lm = self.materialize(l.code.as_str(), w);
        let rm = self.materialize(r.code.as_str(), w);
        let res = self.tmp();
        w.w(&format!("let {} = (({}.n) == ({}.n));", res, lm, rm));
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} && {} < {}.n", res, idx, lm));
        let kcmp = self.list_elem_cmp(
            &lkty,
            &rkty,
            &format!("{}.vals[{}].k", lm, idx),
            &format!("{}.vals[{}].k", rm, idx),
        )?;
        let vcmp = self.list_elem_cmp(
            &lvty,
            &rvty,
            &format!("{}.vals[{}].v", lm, idx),
            &format!("{}.vals[{}].v", rm, idx),
        )?;
        w.w(&format!("{} = ({} && {});", res, kcmp, vcmp));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        let code = if is_ne {
            format!("(!{})", res)
        } else {
            res
        };
        Ok(Val::new(Code::Str(code), Ty::Bool, None))
    }

    /// Key/value types of a MapOut struct's pair struct, read from
    /// the struct registry (vals field -> pair struct -> k/v fields).
    fn map_pair_tys(&self, ty: &Ty) -> Result<(Ty, Ty), Refusal> {
        let name = match ty {
            Ty::Struct(s) => s.clone(),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "map value without MapOut struct".to_string(),
                ))
            }
        };
        let fields = self.struct_fields(&name)?;
        let pair_name = fields
            .iter()
            .find(|(n, _)| n == "vals")
            .and_then(|(_, t)| match t {
                Ty::List(e, _) => match &**e {
                    Ty::Struct(p) => Some(p.clone()),
                    _ => None,
                },
                _ => None,
            })
            .ok_or_else(|| {
                Refusal::new("4012", "map struct without vals field".to_string())
            })?;
        let pair_fields = self.struct_fields(&pair_name)?;
        let kty = pair_fields
            .iter()
            .find(|(n, _)| n == "k")
            .map(|(_, t)| t.clone())
            .ok_or_else(|| {
                Refusal::new("4012", "map pair without k field".to_string())
            })?;
        let vty = pair_fields
            .iter()
            .find(|(n, _)| n == "v")
            .map(|(_, t)| t.clone())
            .ok_or_else(|| {
                Refusal::new("4012", "map pair without v field".to_string())
            })?;
        Ok((kty, vty))
    }

}
