//! G18 (K1): map values across function boundaries — the MapOut
//! out-struct as a parameter type, a return type, and a call-site
//! argument (with capacity widening). Split out of lib.rs / call.rs /
//! stmt.rs (700-line file cap).
use crate::{Translator, Writer};
use esa_ast::{FnInfo, Refusal, Ty, Val};

impl Translator {
    /// Convert only a tagged map trace type into the existing
    /// MapOut struct. A list of pairs never takes this path.
    /// Char-list keys/values keep the established Bytes storage.
    pub(crate) fn map_out_from_trace(&mut self, t: &Ty) -> Result<Option<Ty>, Refusal> {
        let (k, v, n) = match t {
            Ty::Map(k, v, 0) if **k == Ty::Unknown && **v == Ty::Unknown => {
                (&Ty::I64, &Ty::I64, 0)
            }
            Ty::Map(k, v, n) => (k.as_ref(), v.as_ref(), *n),
            _ => return Ok(None),
        };
        let kt = match k {
            Ty::List(inner, _) if **inner == Ty::I64 => Ty::Bytes,
            _ => match crate::maps::map_field_ty(k) {
                Some(x) => x,
                None => return Ok(None),
            },
        };
        let vt = match v {
            Ty::List(inner, _) if **inner == Ty::I64 => Ty::Bytes,
            Ty::Map(..) => match self.map_out_from_trace(v)? {
                Some(m) => m,
                None => return Ok(None),
            },
            _ => match crate::maps::map_field_ty(v) {
                Some(x) => x,
                None => return Ok(None),
            },
        };
        if crate::maps::pair_struct_name(&kt, &vt).is_none() {
            return Ok(None);
        }
        let pair = self.map_pair_struct(&kt, &vt)?;
        let mapout = self.map_out_struct(&pair, n)?;
        Ok(Some(Ty::Struct(mapout)))
    }

    /// Zero literal for a map value type: scalars render as
    /// literals; a nested MapOut renders as its zero struct (empty
    /// vals, n: 0). G19 (Item 2): a Bytes zero is bytes_new() —
    /// bytes_new IS available in the installed sla_std (the G17
    /// record that it was not was wrong: it checked the wrong tree;
    /// see RESULT-gate19 §0(b)).
    pub(crate) fn zero_map_value(&mut self, ty: &Ty) -> Result<String, Refusal> {
        match ty {
            Ty::F64 => Ok("0.0".to_string()),
            Ty::Bool => Ok("false".to_string()),
            Ty::Bytes => Ok("bytes_new()".to_string()),
            Ty::Struct(s) => {
                if !self.is_map_out_ty(&Ty::Struct(s.clone())) {
                    return Err(Refusal::new(
                        "4012",
                        "map zero on non-map struct value".to_string(),
                    ));
                }
                let fields = self.struct_fields(s)?;
                let (pair, cap) = match &fields[0].1 {
                    Ty::List(e, n) => match &**e {
                        Ty::Struct(p) => (p.clone(), *n),
                        _ => {
                            return Err(Refusal::new(
                                "4012",
                                "map zero on bad MapOut".to_string(),
                            ))
                        }
                    },
                    _ => {
                        return Err(Refusal::new(
                            "4012",
                            "map zero on bad MapOut".to_string(),
                        ))
                    }
                };
                let zp = self.zero_map_pair(&pair)?;
                let vals = if cap == 0 {
                    format!("[{}; 0]", zp)
                } else {
                    let zeros: Vec<_> = (0..cap).map(|_| zp.as_str()).collect();
                    format!("[{}]", zeros.join(", "))
                };
                Ok(format!("{} {{ vals: {}, n: 0 }}", s, vals))
            }
            _ => Ok("0".to_string()),
        }
    }

    /// Zero literal for one pair struct: `{k: <zero>, v: <zero>}`.
    pub(crate) fn zero_map_pair(&mut self, pair_name: &str) -> Result<String, Refusal> {
        let pfields = self.struct_fields(pair_name)?;
        let kz = self.zero_map_value(&pfields[0].1)?;
        let vz = self.zero_map_value(&pfields[1].1)?;
        Ok(format!("{} {{ k: {}, v: {} }}", pair_name, kz, vz))
    }

    /// G18 (K1): pass a lowered map value as a call argument whose
    /// wanted type is a MapOut struct. The same MapOut passes as-is
    /// (moved, no copy, no new owner); the same pair struct at a
    /// different capacity is widened into a fresh MapOut of the
    /// wanted capacity (n = the runtime count, guarded by a runtime
    /// check — the capacity is static but the count is runtime, so
    /// the check is the map analogue of the list version's static
    /// size refusal). A different pair struct is 4011; a non-map
    /// value is 4012 (a genuine list of 2-tuples is not a map).
    /// G19 (Item 4): a map whose values are nested maps widens by
    /// deep copy (pairs differing only in inner MapOut capacity,
    /// or the same pair struct — a pair copy would alias the nested
    /// array, the G11 rule).
    pub(crate) fn widen_map_arg(
        &mut self,
        v: &Val,
        want_name: &str,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        if let Ty::Struct(s) = &v.ty {
            if s == want_name {
                return Ok(v.code.as_str().to_string());
            }
        }
        if !self.is_map_out_ty(&v.ty) {
            return Err(Refusal::new(
                "4012",
                "map parameter got non-map value".to_string(),
            ));
        }
        let (pair_v, _, vty) = self.map_pair_of(v)?;
        let want_fields = self.struct_fields(want_name)?;
        let pair_w = match &want_fields[0].1 {
            Ty::List(e, _) => match &**e {
                Ty::Struct(p) => p.clone(),
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "map parameter has bad vals field".to_string(),
                    ))
                }
            },
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "map parameter has bad vals field".to_string(),
                ))
            }
        };
        // G19 (Item 4): pairs differing only in inner MapOut
        // capacity widen by deep copy; any other pair difference is
        // still 4011. A nested map value likewise widens by deep
        // copy (a pair copy would alias the nested array — the G11
        // rule), including when the pair structs already match.
        if pair_v != pair_w && !self.pair_compat_up_to_cap(&pair_v, &pair_w) {
            return Err(Refusal::new(
                "4011",
                "map parameter pair type mismatch".to_string(),
            ));
        }
        if self.is_map_out_ty(&vty) {
            return self.deep_copy_map_out(v, want_name, w);
        }
        let want_cap = match &want_fields[0].1 {
            Ty::List(_, n) => *n,
            _ => unreachable!(),
        };
        let src = self.materialize(v.code.as_str(), w);
        let tmp = self.tmp();
        let zero = self.zero_map_pair(&pair_w)?;
        let zeros: Vec<String> = (0..want_cap).map(|_| zero.clone()).collect();
        w.w(&format!("let {} = [{}];", tmp, zeros.join(", ")));
        let p = self.panic();
        w.w(&format!(
            "if {}.n > {} {{ panic({}); }};",
            src, want_cap, p
        ));
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}.n", idx, src));
        w.w(&format!("{}[{}] = {}.vals[{}];", tmp, idx, src, idx));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        Ok(format!("{} {{ vals: {}, n: {}.n }}", want_name, tmp, src))
    }

    /// Build the out-struct `{vals, n}` for a map-returning scalar
    /// function (G18 K1) from a lowered MapOut value. The MapOut is
    /// ALWAYS copied into a fresh array of the out size — never
    /// aliased (the G11 Item 5 double-free rule: the source may be
    /// a temp holding another call's out-struct). A non-map value
    /// or a pair-type mismatch refuses loudly; an over-long runtime
    /// count panics with an esa diagnostic instead of truncating
    /// (the count is runtime, so the check is runtime — the map
    /// analogue of the list version's static size refusal).
    pub(crate) fn build_map_return_struct(
        &mut self,
        v: &Val,
        info: &FnInfo,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        let out_name = info.out_struct.clone().ok_or_else(|| {
            Refusal::new("4012", "map return without out struct".to_string())
        })?;
        let fields = self.struct_fields(&out_name)?;
        let (pair_out, n) = match &fields[0].1 {
            Ty::List(e, n) => match &**e {
                Ty::Struct(p) => (p.clone(), *n),
                _ => {
                    return Err(Refusal::new(
                        "4012",
                        "map return struct has no pair vals field".to_string(),
                    ))
                }
            },
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "map return struct has no list vals field".to_string(),
                ))
            }
        };
        if !self.is_map_out_ty(&v.ty) {
            return Err(Refusal::new(
                "4012",
                "map return value is not a map".to_string(),
            ));
        }
        let (pair_v, _, _) = self.map_pair_of(v)?;
        if pair_v != pair_out {
            return Err(Refusal::new(
                "4011",
                "map return pair type mismatch".to_string(),
            ));
        }
        let src = self.materialize(v.code.as_str(), w);
        if n == 0 {
            // No element can be copied out of a zero-capacity map.
            // Use the typed empty array form instead of untyped [].
            w.w(&format!("if {}.n != 0 {{ panic({}); }};", src, self.panic()));
            return self.zero_map_value(&Ty::Struct(out_name));
        }
        let tmp = self.tmp();
        let zero = self.zero_map_pair(&pair_out)?;
        let zeros: Vec<String> = (0..n).map(|_| zero.clone()).collect();
        w.w(&format!("let {} = [{}];", tmp, zeros.join(", ")));
        let p = self.panic();
        w.w(&format!("if {}.n > {} {{ panic({}); }};", src, n, p));
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}.n", idx, src));
        w.w(&format!("{}[{}] = {}.vals[{}];", tmp, idx, src, idx));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        Ok(format!("{} {{ vals: {}, n: {}.n }}", out_name, tmp, src))
    }
}
