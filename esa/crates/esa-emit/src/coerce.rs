//! G28: numeric/atom coercion — moved out of lib.rs so lib.rs stays
//! under the 700-line cap (the Translator method is unchanged).
use crate::{Translator, Writer};
use esa_ast::{Refusal, Ty, Val, Value};

impl Translator {
    pub fn coerce(&self, val: &Val, to_type: &Ty) -> Result<Val, Refusal> {
        if val.ty == *to_type {
            return Ok(val.clone());
        }
        if val.ty == Ty::I64 && *to_type == Ty::F64 {
            let code = &val.code;
            if let crate::Code::Str(s) = code {
                let stripped = s.strip_prefix('-').unwrap_or(s.as_str());
                if !stripped.is_empty() && stripped.chars().all(|c| c.is_ascii_digit()) {
                    let n: i64 = s.parse().unwrap_or(0);
                    let static_f = match &val.statik {
                        Some(Value::Int(i)) => Some(Value::Float(*i as f64)),
                        Some(Value::Float(f)) => Some(Value::Float(*f)),
                        _ => None,
                    };
                    return Ok(Val::new(
                        crate::Code::Str(esa_ast::ty::float_lit(n as f64)),
                        Ty::F64,
                        static_f,
                    ));
                }
            }
            return Ok(Val::new(
                crate::Code::Str(format!("({} as f64)", val.code.as_str())),
                Ty::F64,
                None,
            ));
        }
        if val.ty == Ty::F64 && *to_type == Ty::I64 {
            return Ok(Val::new(
                crate::Code::Str(format!("({} as i64)", val.code.as_str())),
                Ty::I64,
                None,
            ));
        }
        if val.ty == Ty::Atom && *to_type == Ty::I64 {
            return Ok(Val::new(val.code.clone(), Ty::I64, val.statik.clone()));
        }
        if val.ty == Ty::I64 && *to_type == Ty::Atom {
            return Ok(Val::new(val.code.clone(), Ty::Atom, val.statik.clone()));
        }
        if let (Ty::List(ea, _), Ty::List(eb, nb)) = (&val.ty, to_type) {
            return self.coerce_list(val, ea, eb, *nb, to_type);
        }
        Err(Refusal::new(
            "4011",
            format!("cannot coerce {:?} to {:?}", val.ty, to_type),
        ))
    }

    /// G40 (item 1): coerce with a Writer fallback for non-literal
    /// lists. The static `coerce` handles literals (re-render) and
    /// scalars; a non-literal List whose element type or capacity
    /// differs stays 4011 there (it has no Writer to emit a copy
    /// loop). Here, on exactly that failure, emit a runtime copy
    /// loop: allocate a zero-filled array of the target capacity,
    /// while-copy the runtime length's elements (each coerced by
    /// the scalar arms), and return the new Pair with the source
    /// length code and the source statik. The loop is in bounds:
    /// join_types takes the max capacity, so the target capacity
    /// covers every source's runtime length. G42 (B1): nested-list
    /// elements copy through a nested loop (the per-element probe
    /// recurses -- see coerce_nested_check); element types with
    /// no zero literal and Str-coded lists still refuse 4011.
    pub(crate) fn coerce_w(
        &mut self,
        val: &Val,
        to_type: &Ty,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        match self.coerce(val, to_type) {
            Ok(v) => return Ok(v),
            Err(e) => {
                let (ea, eb, nb) = match (&val.ty, to_type) {
                    (Ty::List(ea, _), Ty::List(eb, nb)) => {
                        ((**ea).clone(), (**eb).clone(), *nb)
                    }
                    _ => return Err(e),
                };
                let (arr, len) = match &val.code {
                    crate::Code::Pair(a, l) => (a.clone(), l.clone()),
                    _ => return Err(e),
                };
                if strip_array_literal(&arr).is_some() {
                    return Err(e);
                }
                // Pre-checks before emitting anything: the element
                // coercion must succeed on a probe element, and the
                // target element type must have a zero literal.
                // G42 (B1): a nested-list element's static probe
                // fails (not a literal), so validate the element
                // pair recursively instead -- the nested loop below
                // handles it.
                self.coerce_nested_check(&ea, &eb)?;
                let zero = zero_code(&eb)?;
                let new_arr = self.tmp();
                w.w(&format!(
                    "let {} = {};",
                    new_arr,
                    crate::nest_pair::repeat_array(&zero, nb)
                ));
                let idx = self.tmp();
                w.w(&format!("let {} = 0;", idx));
                w.open(&format!("while {} < {}", idx, len));
                // G42 (B1): a nested-list element coerces through
                // the Writer fallback itself (a nested copy loop).
                // Its length for the inner loop is its static
                // capacity: the inner array is declared with that
                // many slots, dead slots stay zero, and the true
                // lengths live in the lens (see below).
                let elem = if let Ty::List(_, na) = &ea {
                    Val::new(
                        crate::Code::Pair(
                            format!("{}[{}]", arr, idx),
                            na.to_string(),
                        ),
                        ea.clone(),
                        None,
                    )
                } else {
                    Val::new(
                        crate::Code::Str(format!("{}[{}]", arr, idx)),
                        ea.clone(),
                        None,
                    )
                };
                let cv = self.coerce_w(&elem, &eb, w)?;
                w.w(&format!(
                    "{}[{}] = {};",
                    new_arr,
                    idx,
                    crate::expr::elem_code(&cv)?
                ));
                w.w(&format!("{} = {} + 1;", idx, idx));
                w.close_nosemi();
                let mut nv = Val::new(
                    crate::Code::Pair(new_arr, len),
                    to_type.clone(),
                    val.statik.clone(),
                );
                // G42 (B1): a nested coercion keeps the source's
                // threaded shape (the lens array still holds the
                // true inner lengths; only capacities grow). A flat
                // coercion keeps the G40 behaviour (no shape).
                if matches!(ea, Ty::List(..)) {
                    if let Some(shape) = val.shape.clone() {
                        nv = nv.with_shape(shape);
                    }
                }
                Ok(nv)
            }
        }
    }

    /// G42 (B1): type-only check that a list element type can be
    /// coerced to another, recursing into nested lists. The static
    /// `coerce` decides scalars and literals; a List-vs-List pair
    /// whose static probe fails is checked per inner element type
    /// instead (the nested copy loop copies by static inner
    /// capacity, so no runtime inner length is needed). Runs
    /// before any emission, so an uncoercible pair refuses 4011
    /// with nothing emitted.
    fn coerce_nested_check(&self, ea: &Ty, eb: &Ty) -> Result<(), Refusal> {
        let probe = Val::new(crate::Code::Str("0".to_string()), ea.clone(), None);
        match self.coerce(&probe, eb) {
            Ok(_) => Ok(()),
            Err(_) => match (ea, eb) {
                (Ty::List(ia, _), Ty::List(ib, _)) => {
                    let _ = zero_code(eb)?;
                    self.coerce_nested_check(ia, ib)
                }
                _ => Err(Refusal::new(
                    "4011",
                    format!("cannot coerce {:?} to {:?}", ea, eb),
                )),
            },
        }
    }

    /// Render list-literal elements, coercing each to the joined
    /// element type (G29: [1, 2.5] joins to F64; rendering the int
    /// element as "1" makes sa reject the array literal as mixed
    /// element tags). No-op when types already match.
    pub fn list_elem_codes(&self, elems: &[Val], et: &Ty) -> Result<Vec<String>, Refusal> {
        let mut parts: Vec<String> = Vec::new();
        for e in elems {
            let e = self.coerce(e, et)?;
            parts.push(crate::expr::elem_code(&e)?);
        }
        Ok(parts)
    }

    /// G32: coerce a list value to another list type. Only array
    /// literals can be re-rendered (padded with zeros up to the
    /// target capacity); a non-literal with a differing element
    /// type or capacity stays 4011 -- element-wise coercion needs
    /// a copy loop, which coerce cannot emit (it has no Writer).
    /// Element types coerce recursively, so nested literals pad
    /// at every level. The static value is preserved: padding
    /// only changes the rendered code, never the logical value
    /// (the Pair length string keeps the true length).
    fn coerce_list(
        &self,
        val: &Val,
        ea: &Ty,
        eb: &Ty,
        nb: usize,
        to_type: &Ty,
    ) -> Result<Val, Refusal> {
        let refusal = || {
            Refusal::new(
                "4011",
                format!("cannot coerce {:?} to {:?}", val.ty, to_type),
            )
        };
        let (arr, len_s) = match &val.code {
            crate::Code::Pair(a, ln) => (a.clone(), Some(ln.clone())),
            crate::Code::Str(s) => (s.clone(), None),
            _ => return Err(refusal()),
        };
        // G52 (B): an empty list renders as a repeat form (`[0; 0]`,
        // `[0.0; 0]`, ...), not as a literal with elements. Splitting
        // `[0; 0]` on top-level commas yields the single fake element
        // `0; 0`, which coerces to `(0; 0 as f64)` — a bogus
        // 1-element array that sa-test rejects (`[[1.0], []]`).
        // The Pair length string is the true length, so `0` means
        // the list is empty: re-emit for the target element type
        // (the same zero arms as listlit.rs G49) instead of
        // splitting. The rendered array is sized to the TARGET
        // capacity nb: the outer array's elements must share one
        // array type, so an empty inner list coerced to List(F64,1)
        // renders as `[0.0]` (explicit pad, the D2 precedent —
        // length string stays "0", the true length), not `[0.0; 0]`
        // (which is [f64;0], a different type from the sibling
        // [f64;1] — sa rejects the outer array as heterogeneous).
        // Only a zero-capacity target keeps the repeat form (bare
        // `[]` is untypable in sa). The static value is preserved
        // (an empty list).
        if len_s.as_deref() == Some("0") {
            let zero = match eb {
                Ty::F64 => "0.0",
                Ty::Bytes => "0u8",
                Ty::Bool => "false",
                _ => "0",
            };
            // muse 48588: repeat form at every capacity (the
            // enumerated form expanded per element in sla).
            let rep = format!("[{}; {}]", zero, nb);
            let code = crate::Code::Pair(rep, "0".to_string());
            return Ok(Val::new(code, to_type.clone(), val.statik.clone()));
        }
        let inner = match strip_array_literal(&arr) {
            Some(s) => s,
            None => return Err(refusal()),
        };
        // muse 48588: a repeat-form literal `[z; n]` (zero_array /
        // lists:duplicate emission) coerces element-wise on the
        // single element code, not by splitting (split would read
        // "z; n" as one element). Same capacity keeps the repeat
        // form; a wider target pads with the target zero.
        if let Some((elem, count)) = parse_repeat_literal(inner) {
            if count > nb {
                return Err(refusal());
            }
            let ev = Val::new(crate::Code::Str(elem), ea.clone(), None);
            let cv = self.coerce(&ev, eb)?;
            let cv_code = crate::expr::elem_code(&cv)?;
            let arr = if count == nb {
                crate::nest_pair::repeat_array(&cv_code, nb)
            } else {
                let mut out: Vec<String> = vec![cv_code; count];
                for _ in count..nb {
                    out.push(zero_code(eb)?);
                }
                format!("[{}]", out.join(", "))
            };
            let code = match len_s {
                Some(ln) => crate::Code::Pair(arr, ln),
                None => crate::Code::Str(arr),
            };
            return Ok(Val::new(code, to_type.clone(), val.statik.clone()));
        }
        let parts = split_top_level(inner);
        if parts.len() > nb {
            return Err(refusal());
        }
        let mut out: Vec<String> = Vec::new();
        for p in &parts {
            let ev = Val::new(crate::Code::Str(p.clone()), ea.clone(), None);
            let cv = self.coerce(&ev, eb)?;
            out.push(crate::expr::elem_code(&cv)?);
        }
        for _ in parts.len()..nb {
            out.push(zero_code(eb)?);
        }
        let arr = format!("[{}]", out.join(", "));
        let code = match len_s {
            Some(ln) => crate::Code::Pair(arr, ln),
            None => crate::Code::Str(arr),
        };
        Ok(Val::new(code, to_type.clone(), val.statik.clone()))
    }
}

/// G32: split an array-literal body on top-level commas.
/// Tracks (), [], {} depth and double-quoted strings, so nested
/// literals and calls stay whole.
pub(crate) fn split_top_level(s: &str) -> Vec<String> {
    let mut parts: Vec<String> = Vec::new();
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    let mut cur = String::new();
    for c in s.chars() {
        if in_str {
            cur.push(c);
            if esc {
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => {
                in_str = true;
                cur.push(c);
            }
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(c);
            }
            ')' | ']' | '}' => {
                depth -= 1;
                cur.push(c);
            }
            ',' if depth == 0 => {
                parts.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur.trim().to_string());
    }
    parts
}

/// muse 48588: parse a repeat-form array literal body `z; n`
/// (the inside of `[z; n]`) into (element code, count). The
/// semicolon must be top-level (not inside nested brackets or a
/// string) and the count a plain non-negative integer; anything
/// else is not a repeat literal.
pub(crate) fn parse_repeat_literal(inner: &str) -> Option<(String, usize)> {
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    for (i, c) in inner.char_indices() {
        if in_str {
            if esc {
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ';' if depth == 0 => {
                let elem = inner[..i].trim().to_string();
                let count: usize = inner[i + 1..].trim().parse().ok()?;
                if elem.is_empty() {
                    return None;
                }
                return Some((elem, count));
            }
            _ => {}
        }
    }
    None
}

/// G32: strip the outer brackets of an array-literal code string.
/// Returns None when the code is not a literal (a path, a temp, a
/// call, or an expression such as `[1] ++ [2]`) -- the caller then
/// refuses loudly instead of guessing. The bracket matching the
/// opening one must be the last character.
pub(crate) fn strip_array_literal(code: &str) -> Option<&str> {
    let t = code.trim();
    if !t.starts_with('[') {
        return None;
    }
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    for (i, c) in t.char_indices() {
        if in_str {
            if esc {
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    return if i == t.len() - 1 {
                        Some(&t[1..t.len() - 1])
                    } else {
                        None
                    };
                }
            }
            _ => {}
        }
    }
    None
}

/// G32: the zero (dead-slot) literal for a type, used to pad a
/// list literal up to its joined capacity. The padded slots are
/// never read (lengths stay true), so the value only has to be
/// well-typed. Bytes pads with `bytes_new()` (the mk precedent in
/// list_eq_bytes.sla); a List pads with a zero list of the same
/// shape.
fn zero_code(ty: &Ty) -> Result<String, Refusal> {
    match ty {
        Ty::I64 => Ok("0".to_string()),
        Ty::F64 => Ok("0.0".to_string()),
        Ty::Bool => Ok("false".to_string()),
        Ty::Atom => Ok("0".to_string()),
        Ty::Bytes => Ok("bytes_new()".to_string()),
        Ty::List(inner, n) => {
            if *n == 0 {
                return Err(Refusal::new(
                    "4011",
                    "cannot pad a zero-capacity list".to_string(),
                ));
            }
            let z = zero_code(inner)?;
            Ok(crate::nest_pair::repeat_array(&z, *n))
        }
        _ => Err(Refusal::new(
            "4011",
            format!("no zero literal for {:?}", ty),
        )),
    }
}
