//! G18 (K1): runtime maps operations — maps:get/put/update on a
//! MapOut value with no static value (a function parameter, or a
//! value returned by a map-returning call). The static path in
//! maps.rs handles statically known maps; this file handles the
//! rest. Split out of maps.rs (700-line file cap).
use crate::expr::VEnv;
use crate::{Translator, Writer};
use esa_ast::{Code, Node, Refusal, Ty, Val};

impl Translator {
    /// Fallback for lower_maps_call when map_static fails: if the
    /// call is get/put/update, try the runtime path; otherwise
    /// return the original static refusal unchanged.
    pub(crate) fn maps_rt(
        &mut self,
        name: &str,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        err: Refusal,
    ) -> Result<Val, Refusal> {
        match (name, args.len()) {
            ("get", 2) | ("get", 3) | ("put", 3) | ("update", 3) => {
                self.lower_maps_runtime(name, args, env, w, atoms)
            }
            // G19 (Item 1): runtime keys/values/to_list/size/is_key/
            // remove on a runtime map (a function parameter, or a
            // value returned by a map-returning call).
            ("size", 1) => self.lower_maps_runtime_size(&args[0], env, w, atoms),
            ("is_key", 2) => {
                self.lower_maps_runtime_is_key(&args[0], &args[1], env, w, atoms)
            }
            ("keys", 1) | ("values", 1) => {
                self.lower_maps_runtime_keys_values(name, &args[0], env, w, atoms)
            }
            ("to_list", 1) => self.lower_maps_runtime_to_list(&args[0], env, w, atoms),
            ("remove", 2) => {
                self.lower_maps_runtime_remove(&args[0], &args[1], env, w, atoms)
            }
            _ => Err(err),
        }
    }

    /// Lower the map argument of a runtime maps operation: the map
    /// must be a MapOut value. Returns (materialized map temp, pair
    /// struct name, key type, value type, static capacity).
    fn runtime_map_parts(
        &mut self,
        m_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<(String, String, Ty, Ty, usize), Refusal> {
        let m = self.lower_expr(m_node, env, w, atoms, None)?;
        if !self.is_map_out_ty(&m.ty) {
            return Err(Refusal::new(
                "4012",
                "maps operation on non-map".to_string(),
            ));
        }
        let (pair_name, kty, vty) = self.map_pair_of(&m)?;
        let m_tmp = self.materialize(m.code.as_str(), w);
        let mfields = self.struct_fields(match &m.ty {
            Ty::Struct(s) => s,
            _ => unreachable!(),
        })?;
        let cap = match &mfields[0].1 {
            Ty::List(_, n) => *n,
            _ => unreachable!(),
        };
        Ok((m_tmp, pair_name, kty, vty, cap))
    }

    /// G19 (Item 1): maps:size/1 on a runtime map reads m.n.
    fn lower_maps_runtime_size(
        &mut self,
        m_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (m_tmp, _, _, _, _) = self.runtime_map_parts(m_node, env, w, atoms)?;
        Ok(Val::new(
            Code::Str(format!("{}.n", m_tmp)),
            Ty::I64,
            None,
        ))
    }

    /// G19 (Item 1): maps:is_key/2 on a runtime map — a linear
    /// search returning Bool.
    fn lower_maps_runtime_is_key(
        &mut self,
        k_node: &Node,
        m_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (m_tmp, _, kty, _, _) = self.runtime_map_parts(m_node, env, w, atoms)?;
        let (key_code, key_is_bytes) =
            self.lower_maps_runtime_key(k_node, &kty, env, w, atoms)?;
        let res = self.tmp();
        w.w(&format!("let {} = false;", res));
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}.n", idx, m_tmp));
        w.open(&format!(
            "if {}",
            self.map_key_eq(&m_tmp, &idx, &key_code, key_is_bytes)
        ));
        w.w(&format!("{} = true;", res));
        w.close();
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        Ok(Val::new(Code::Str(res), Ty::Bool, None))
    }

    /// G19 (Item 1): maps:keys/1 and maps:values/1 on a runtime
    /// map — build the result array from the vals (scalar elements
    /// only). The result Ty uses the source MapOut capacity as the
    /// static bound; the runtime count governs. G25: Bytes
    /// keys/values are allowed now — the array build is
    /// type-agnostic (zero_map_value(Bytes) is bytes_new(), the
    /// copy loop moves Bytes values) and the result is a proper
    /// List(Bytes) value; only the PRINT of such a list stays
    /// refused downstream (4013, no bytes-to-string in SLA — see
    /// G21), and nested-map values still refuse 4012 (returning
    /// them would alias the source array).
    fn lower_maps_runtime_keys_values(
        &mut self,
        name: &str,
        m_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (m_tmp, _, kty, vty, cap) = self.runtime_map_parts(m_node, env, w, atoms)?;
        let ety = if name == "keys" { kty } else { vty };
        if self.is_map_out_ty(&ety) {
            return Err(Refusal::new(
                "4012",
                format!(
                    "maps:{} on a runtime map with nested map {} has no runtime form",
                    name,
                    if name == "keys" { "keys" } else { "values" }
                ),
            ));
        }
        let field = if name == "keys" { "k" } else { "v" };
        let zero = self.zero_map_value(&ety)?;
        let out = self.tmp();
        w.w(&format!(
            "let {} = {};",
            out,
            crate::nest_pair::repeat_array(&zero, cap)
        ));
        let cnt = self.tmp();
        w.w(&format!("let {} = 0;", cnt));
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}.n", idx, m_tmp));
        w.w(&format!(
            "{}[{}] = {}.vals[{}].{};",
            out, cnt, m_tmp, idx, field
        ));
        w.w(&format!("{} = {} + 1;", cnt, cnt));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        Ok(Val::new(
            Code::Pair(out, cnt),
            Ty::List(Box::new(ety), cap),
            None,
        ))
    }

    /// G19 (Item 1): maps:to_list/1 on a runtime map — the result
    /// is the MapOut's own vals array with the map's length, the
    /// same shape as the static path (lower_maps_to_list). Bytes
    /// keys/values stay loud 4012 (no runtime print form).
    fn lower_maps_runtime_to_list(
        &mut self,
        m_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (m_tmp, pair_name, kty, vty, cap) =
            self.runtime_map_parts(m_node, env, w, atoms)?;
        if kty == Ty::Bytes || vty == Ty::Bytes {
            return Err(Refusal::new(
                "4012",
                "maps:to_list on a runtime map with Bytes keys/values has no runtime form"
                    .to_string(),
            ));
        }
        Ok(Val::new(
            Code::Pair(format!("{}.vals", m_tmp), format!("{}.n", m_tmp)),
            Ty::List(Box::new(Ty::Struct(pair_name)), cap),
            None,
        ))
    }

    /// G19 (Item 1): maps:remove/2 on a runtime map — rebuild the
    /// MapOut like put, skipping the matching key (map keys are
    /// unique, so at most one pair is skipped; a missing key copies
    /// the map as-is). The out capacity is the source capacity:
    /// removal never grows the map.
    fn lower_maps_runtime_remove(
        &mut self,
        k_node: &Node,
        m_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (m_tmp, pair_name, kty, _, cap) =
            self.runtime_map_parts(m_node, env, w, atoms)?;
        let (key_code, key_is_bytes) =
            self.lower_maps_runtime_key(k_node, &kty, env, w, atoms)?;
        let out_name = self.map_out_struct(&pair_name, cap)?;
        let tmp = self.tmp();
        let zero = self.zero_map_pair(&pair_name)?;
        w.w(&format!(
            "let {} = {};",
            tmp,
            crate::nest_pair::repeat_array(&zero, cap)
        ));
        let i = self.tmp();
        let j = self.tmp();
        w.w(&format!("let {} = 0;", i));
        w.w(&format!("let {} = 0;", j));
        w.open(&format!("while {} < {}.n", i, m_tmp));
        w.open(&format!(
            "if {}",
            self.map_key_ne(&m_tmp, &i, &key_code, key_is_bytes)
        ));
        w.w(&format!("{}[{}] = {}.vals[{}];", tmp, j, m_tmp, i));
        w.w(&format!("{} = {} + 1;", j, j));
        w.close();
        w.w(&format!("{} = {} + 1;", i, i));
        w.close_nosemi();
        Ok(Val::new(
            Code::Str(format!("{} {{ vals: {}, n: {} }}", out_name, tmp, j)),
            Ty::Struct(out_name),
            None,
        ))
    }

    fn lower_maps_runtime(
        &mut self,
        name: &str,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        // The map argument: get -> args[1], put/update -> args[2].
        let m_node = match (name, args.len()) {
            ("get", 2) | ("get", 3) => &args[1],
            ("put", 3) | ("update", 3) => &args[2],
            _ => unreachable!(),
        };
        let m = self.lower_expr(m_node, env, w, atoms, None)?;
        if !self.is_map_out_ty(&m.ty) {
            return Err(Refusal::new(
                "4012",
                format!("maps:{} on non-map", name),
            ));
        }
        match (name, args.len()) {
            ("get", 2) => {
                self.lower_maps_runtime_get(&args[0], &m, None, env, w, atoms)
            }
            ("get", 3) => {
                self.lower_maps_runtime_get(&args[0], &m, Some(&args[2]), env, w, atoms)
            }
            ("put", 3) | ("update", 3) => {
                self.lower_maps_runtime_put(name, &args[0], &args[1], &m, env, w, atoms)
            }
            _ => unreachable!(),
        }
    }

    /// The runtime key code for a get/put on a runtime map, plus
    /// whether the key is Bytes. An atom or integer key lowers to
    /// an i64 expression (the pair's k field is I64). G19 (Item 2):
    /// when the map's key type is Bytes, a static string/binary
    /// key materializes into a Bytes temp (bytes_from_str); a
    /// Bytes-typed value passes through as its code; a non-static
    /// string (a variable holding a char list) has no Bytes form
    /// and is refused 4012. A float key has no defined term order
    /// at runtime and is refused 4012.
    /// Returns (key code, is_bytes).
    fn lower_maps_runtime_key(
        &mut self,
        k_node: &Node,
        kty: &Ty,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<(String, bool), Refusal> {
        let kv = self.lower_expr(k_node, env, w, atoms, None)?;
        if *kty == Ty::Bytes {
            if kv.ty == Ty::Bytes {
                return Ok((kv.code.as_str().to_string(), true));
            }
            if let Some(sv) = &kv.statik {
                let code = self.bytes_from_static(sv, w)?;
                return Ok((code, true));
            }
            return Err(Refusal::new(
                "4012",
                "maps:get/put on a runtime map needs a static string/binary key".to_string(),
            ));
        }
        if kv.ty == Ty::Atom || kv.ty == Ty::I64 {
            return Ok((kv.code.as_str().to_string(), false));
        }
        Err(Refusal::new(
            "4012",
            "maps:get/put on a runtime map needs an atom/integer key".to_string(),
        ))
    }

    /// G19 (Item 2): the runtime key-equality condition for a
    /// linear search over a MapOut's vals. Atom/integer keys
    /// compare with ==; Bytes keys compare with bytes_eq (the key
    /// temp is distinct from the map temp, so no double borrow).
    fn map_key_eq(&self, m_tmp: &str, idx: &str, key_code: &str, key_is_bytes: bool) -> String {
        if key_is_bytes {
            format!("bytes_eq(&{}.vals[{}].k, &{})", m_tmp, idx, key_code)
        } else {
            format!("{}.vals[{}].k == {}", m_tmp, idx, key_code)
        }
    }

    /// G19 (Item 1): the negation of map_key_eq, for remove's
    /// copy-unless-matching loop.
    fn map_key_ne(&self, m_tmp: &str, idx: &str, key_code: &str, key_is_bytes: bool) -> String {
        if key_is_bytes {
            format!("(!bytes_eq(&{}.vals[{}].k, &{}))", m_tmp, idx, key_code)
        } else {
            format!("{}.vals[{}].k != {}", m_tmp, idx, key_code)
        }
    }

    /// G19 (Items 3-4): the (pair struct name, capacity) of a
    /// MapOut struct name, from its struct definition.
    fn map_out_parts_of(&self, name: &str) -> Result<(String, usize), Refusal> {
        let fields = self.struct_fields(name)?;
        match &fields[0].1 {
            Ty::List(e, n) => match &**e {
                Ty::Struct(p) => Ok((p.clone(), *n)),
                _ => Err(Refusal::new(
                    "4012",
                    "bad MapOut".to_string(),
                )),
            },
            _ => Err(Refusal::new("4012", "bad MapOut".to_string())),
        }
    }

    /// G19 (Item 4): true when two types are equal up to inner
    /// MapOut capacity — the same type, or two MapOut structs whose
    /// pair structs are compatible up to capacity (recursively).
    pub(crate) fn ty_compat_up_to_cap(&self, a: &Ty, b: &Ty) -> bool {
        if a == b {
            return true;
        }
        match (a, b) {
            (Ty::Struct(s1), Ty::Struct(s2))
                if self.is_map_out_ty(a) && self.is_map_out_ty(b) =>
            {
                let (p1, _) = match self.map_out_parts_of(s1) {
                    Ok(x) => x,
                    Err(_) => return false,
                };
                let (p2, _) = match self.map_out_parts_of(s2) {
                    Ok(x) => x,
                    Err(_) => return false,
                };
                self.pair_compat_up_to_cap(&p1, &p2)
            }
            _ => false,
        }
    }

    /// G19 (Item 4): true when two pair structs are compatible up
    /// to capacity — the same key type, and value types compatible
    /// up to capacity.
    pub(crate) fn pair_compat_up_to_cap(&self, p1: &str, p2: &str) -> bool {
        if p1 == p2 {
            return true;
        }
        let (Ok(f1), Ok(f2)) = (self.struct_fields(p1), self.struct_fields(p2)) else {
            return false;
        };
        if f1.len() != 2 || f2.len() != 2 {
            return false;
        }
        if f1[0].1 != f2[0].1 {
            return false;
        }
        self.ty_compat_up_to_cap(&f1[1].1, &f2[1].1)
    }

    /// G19 (Items 3-4): deep-copy a MapOut value into a fresh
    /// MapOut of the wanted struct name. The pair structs must be
    /// compatible up to inner MapOut capacity (same key type;
    /// nested map values with the same pair struct) — otherwise
    /// 4011. The copy allocates a fresh vals array of the wanted
    /// capacity, copies pairs, and deep-copies nested map values
    /// recursively (a pair copy would alias the nested array — the
    /// G11 rule). A runtime count over the wanted capacity panics
    /// with an esa diagnostic (500) instead of truncating. Returns
    /// the new MapOut struct literal string.
    pub(crate) fn deep_copy_map_out(
        &mut self,
        src: &Val,
        want_name: &str,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        let (src_pair, _, _) = self.map_pair_of(src)?;
        let (want_pair, want_cap) = self.map_out_parts_of(want_name)?;
        if !self.pair_compat_up_to_cap(&src_pair, &want_pair) {
            return Err(Refusal::new(
                "4011",
                "map deep copy pair type mismatch".to_string(),
            ));
        }
        let src_tmp = self.materialize(src.code.as_str(), w);
        let narr = self.tmp();
        let nzero = self.zero_map_pair(&want_pair)?;
        w.w(&format!(
            "let {} = {};",
            narr,
            crate::nest_pair::repeat_array(&nzero, want_cap)
        ));
        let p = self.panic();
        w.w(&format!(
            "if {}.n > {} {{ panic({}); }};",
            src_tmp, want_cap, p
        ));
        let pfields = self.struct_fields(&want_pair)?;
        let nested = match &pfields[1].1 {
            Ty::Struct(s) if self.is_map_out_ty(&Ty::Struct(s.clone())) => {
                Some(s.clone())
            }
            _ => None,
        };
        let nidx = self.tmp();
        w.w(&format!("let {} = 0;", nidx));
        w.open(&format!("while {} < {}.n", nidx, src_tmp));
        if let Some(nested_name) = nested {
            let nv_src = Val::new(
                Code::Str(format!("{}.vals[{}].v", src_tmp, nidx)),
                Ty::Struct(nested_name.clone()),
                None,
            );
            let nv = self.deep_copy_map_out(&nv_src, &nested_name, w)?;
            w.w(&format!(
                "{}[{}] = {} {{ k: {}.vals[{}].k, v: {} }};",
                narr, nidx, want_pair, src_tmp, nidx, nv
            ));
        } else {
            w.w(&format!(
                "{}[{}] = {}.vals[{}];",
                narr, nidx, src_tmp, nidx
            ));
        }
        w.w(&format!("{} = {} + 1;", nidx, nidx));
        w.close_nosemi();
        Ok(format!(
            "{} {{ vals: {}, n: {}.n }}",
            want_name, narr, src_tmp
        ))
    }

    /// Runtime maps:get on a non-static map: linear search over the
    /// MapOut vals by key code. A scalar result is read straight
    /// out of the pair; a nested-map result is deep-copied into a
    /// fresh MapOut (G11 rule: never alias an array — the pair
    /// lives inside the source map, which drops at frame exit). A
    /// missing key panics with an esa diagnostic (get/2; native
    /// raises badkey — crash against crash), or yields the default
    /// (get/3).
    pub(crate) fn lower_maps_runtime_get(
        &mut self,
        k_node: &Node,
        m: &Val,
        default_node: Option<&Node>,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (_, kty, vty) = self.map_pair_of(m)?;
        let (key_code, key_is_bytes) =
            self.lower_maps_runtime_key(k_node, &kty, env, w, atoms)?;
        let m_tmp = self.materialize(m.code.as_str(), w);
        let nested = self.is_map_out_ty(&vty);
        // res: the result temp (default, or zero when there is none).
        let res = self.tmp();
        if let Some(dn) = default_node {
            let dv = self.lower_expr(dn, env, w, atoms, None)?;
            let dv = self.coerce(&dv, &vty).map_err(|_| {
                Refusal::new(
                    "4012",
                    "maps:get/3 default type does not match the map value type".to_string(),
                )
            })?;
            w.w(&format!("let {} = {};", res, dv.code.as_str()));
        } else {
            let zero = self.zero_map_value(&vty)?;
            w.w(&format!("let {} = {};", res, zero));
        }
        // ridx: the matched pair index, -1 when absent.
        let ridx = self.tmp();
        w.w(&format!("let {} = -1;", ridx));
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}.n", idx, m_tmp));
        w.open(&format!(
            "if {}",
            self.map_key_eq(&m_tmp, &idx, &key_code, key_is_bytes)
        ));
        w.w(&format!("{} = {};", ridx, idx));
        w.close();
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        if default_node.is_none() {
            let p = self.panic();
            w.w(&format!("if {} == -1 {{ panic({}); }};", ridx, p));
        }
        if nested {
            // G20 (Item 1): deep-copy the matched nested map into
            // a fresh MapOut via deep_copy_map_out — a pair copy
            // would alias its nested array (the G11 rule); the
            // pair's array belongs to the source map, which drops
            // at frame exit. Capacity is checked inside the copy
            // (panics 500 when over).
            let nested_name = match &vty {
                Ty::Struct(s) => s.clone(),
                _ => unreachable!(),
            };
            let nv_src = Val::new(
                Code::Str(format!("{}.vals[{}].v", m_tmp, ridx)),
                vty.clone(),
                None,
            );
            let nv = self.deep_copy_map_out(&nv_src, &nested_name, w)?;
            w.w(&format!("{} = {};", res, nv));
        } else {
            w.w(&format!("{} = {}.vals[{}].v;", res, m_tmp, ridx));
        }
        // The static value is unknown at runtime; downstream
        // static-only operations (print, keys/values) on this Val
        // refuse loudly, as with any dynamic value.
        Ok(Val::new(Code::Str(res), vty, None))
    }

    /// Runtime maps:put/update on a non-static map: rebuild the
    /// MapOut with cap+1 (the new pair may or may not be present
    /// already — n is the runtime count). A matching key is
    /// replaced in place, otherwise the new pair is appended at
    /// position n. The pair order is the source order plus an
    /// unsorted tail — no runtime consumer depends on the sorted
    /// order (static consumers use the tracer's static pairs), and
    /// every later runtime operation searches by key equality.
    /// Nested-map values are deep-copied into a fresh MapOut (G19
    /// Item 3; a pair copy would alias its nested array — the
    /// G11 rule).
    pub(crate) fn lower_maps_runtime_put(
        &mut self,
        name: &str,
        k_node: &Node,
        v_node: &Node,
        m: &Val,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let (pair_name, kty, vty) = self.map_pair_of(m)?;
        let (key_code, key_is_bytes) =
            self.lower_maps_runtime_key(k_node, &kty, env, w, atoms)?;
        let vv = self.lower_expr(v_node, env, w, atoms, None)?;
        // G19 (Item 3): a nested map value is deep-copied into a
        // fresh MapOut of the pair's capacity (a pair copy would
        // alias the nested array — the G11 rule). Any other value
        // coerces as before.
        let vv_code = if self.is_map_out_ty(&vty) && self.is_map_out_ty(&vv.ty) {
            let nested_name = match &vty {
                Ty::Struct(s) => s.clone(),
                _ => unreachable!(),
            };
            self.deep_copy_map_out(&vv, &nested_name, w)?
        } else {
            let vv = self.coerce(&vv, &vty).map_err(|_| {
                Refusal::new(
                    "4012",
                    format!(
                        "maps:{} value type does not match the map's value type",
                        name
                    ),
                )
            })?;
            vv.code.as_str().to_string()
        };
        // The key must coerce to the pair's key type (atom keys are
        // stored as I64 codes; integer keys already are; Bytes keys
        // are materialized as Bytes temps by lower_maps_runtime_key).
        let key_ty_ok = kty == Ty::I64 || kty == Ty::Bytes;
        if !key_ty_ok {
            return Err(Refusal::new(
                "4012",
                format!(
                    "maps:{} key type does not match the map's key type",
                    name
                ),
            ));
        }
        let m_tmp = self.materialize(m.code.as_str(), w);
        let mfields = self.struct_fields(match &m.ty {
            Ty::Struct(s) => s,
            _ => unreachable!(),
        })?;
        let src_cap = match &mfields[0].1 {
            Ty::List(_, n) => *n,
            _ => unreachable!(),
        };
        let out_name = self.map_out_struct(&pair_name, src_cap + 1)?;
        let tmp = self.tmp();
        let zero = self.zero_map_pair(&pair_name)?;
        w.w(&format!(
            "let {} = {};",
            tmp,
            crate::nest_pair::repeat_array(&zero, src_cap + 1)
        ));
        let i = self.tmp();
        let j = self.tmp();
        let found = self.tmp();
        w.w(&format!("let {} = 0;", i));
        w.w(&format!("let {} = 0;", j));
        w.w(&format!("let {} = 0;", found));
        w.open(&format!("while {} < {}.n", i, m_tmp));
        w.open(&format!(
            "if {}",
            self.map_key_eq(&m_tmp, &i, &key_code, key_is_bytes)
        ));
        w.w(&format!(
            "{}[{}] = {} {{ k: {}, v: {} }};",
            tmp, j, pair_name, key_code, vv_code
        ));
        w.w(&format!("{} = 1;", found));
        w.else_();
        w.w(&format!("{}[{}] = {}.vals[{}];", tmp, j, m_tmp, i));
        w.close();
        w.w(&format!("{} = {} + 1;", i, i));
        w.w(&format!("{} = {} + 1;", j, j));
        w.close_nosemi();
        w.open(&format!("if {} == 0", found));
        w.w(&format!(
            "{}[{}] = {} {{ k: {}, v: {} }};",
            tmp, j, pair_name, key_code, vv_code
        ));
        w.w(&format!("{} = {} + 1;", j, j));
        w.close();
        Ok(Val::new(
            Code::Str(format!("{} {{ vals: {}, n: {} }}", out_name, tmp, j)),
            Ty::Struct(out_name),
            None,
        ))
    }
}
