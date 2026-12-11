//! Pattern binding (mirrors Python _bind_pattern/
//! _bind_bin_pattern/_bind_bin_segments).
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::value::{ type_of_value };
use esa_ast::{ BinSize, Code, Node, Refusal, Ty, Val, Value };

impl Translator {
    /// Complete an ordinary expression match (not a clause-head test).
    /// Integer literals require exact integer equality; evaluating the
    /// RHS, performing the check, and returning that same value are
    /// separate steps. Do not trust the trace's `statik` as proof.
    ///
    /// An already-bound scalar variable is an equality pattern, not a
    /// new binding. Compound and clause-head patterns still use their
    /// existing paths.
    pub(crate) fn match_value(
        &mut self,
        pat: &Node,
        mut val: Val,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        if let Node::Var(name) = pat {
            if name != "_" {
                if let Some(bound) = env.get(name) {
                    return self.check_repeated_scalar(bound, val, w);
                }
            }
        }
        let Node::Int(want) = pat else {
            self.bind_pattern(pat, &val, env, w, atoms)?;
            return Ok(val);
        };
        let Code::Str(code) = &val.code else {
            return Err(Refusal::new(
                "4012",
                "integer literal match RHS is not a supported scalar".to_string(),
            ));
        };
        match val.ty {
            Ty::I64 => {
                if let Ok(actual) = code.parse::<i64>() {
                    if actual != *want {
                        w.w(&format!("panic({}); // badmatch", self.panic()));
                    }
                } else {
                    let once = self.tmp();
                    w.w(&format!("let {} = {};", once, code));
                    w.w(&format!(
                        "if {} != {} {{ panic({}); }}; // badmatch",
                        once,
                        want,
                        self.panic()
                    ));
                    val.code = Code::Str(once);
                }
            }
            // Integers never match non-integer scalar terms, regardless
            // of a numeric conversion (or a shared atom-code storage type).
            Ty::F64 | Ty::Bool | Ty::Atom => {
                let once = self.tmp();
                w.w(&format!("let {} = {};", once, code));
                w.w(&format!("panic({}); // badmatch", self.panic()));
                val.code = Code::Str(once);
            }
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "integer literal match RHS is not a supported scalar".to_string(),
                ));
            }
        }
        Ok(val)
    }

    /// Check a repeated plain binding without updating the environment.
    /// The old value must be a stable scalar: replaying an inline call
    /// from an earlier binding could duplicate effects. Until ordinary
    /// binding materializes every such value, refuse that shape loudly.
    fn check_repeated_scalar(
        &mut self,
        bound: &Val,
        mut rhs: Val,
        w: &mut Writer,
    ) -> Result<Val, Refusal> {
        let unsupported = || {
            Refusal::new("4012", "repeated match requires stable scalar bindings".to_string())
        };
        let scalar = |t: &Ty| matches!(t, Ty::I64 | Ty::F64 | Ty::Bool | Ty::Atom);
        let (Code::Str(old), Code::Str(new)) = (&bound.code, &rhs.code) else {
            return Err(unsupported());
        };
        if !scalar(&bound.ty) || !scalar(&rhs.ty) {
            return Err(unsupported());
        }
        let float_literal = |code: &str| {
            code.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
                .unwrap_or(code).parse::<f64>().ok().filter(|v| v.is_finite())
        };
        let literal = |code: &str, ty: &Ty| match ty {
            Ty::I64 | Ty::Atom => code.parse::<i64>().is_ok(),
            Ty::F64 => float_literal(code).is_some(),
            Ty::Bool => matches!(code, "true" | "false"),
            _ => false,
        };
        if !crate::is_simple_path(old) && !literal(old, &bound.ty) {
            return Err(unsupported());
        }
        if matches!((&bound.ty, &rhs.ty), (Ty::Atom, Ty::Bool) | (Ty::Bool, Ty::Atom)) {
            // A bool is an Erlang atom, but not with the same SLA
            // representation. Do not compare their raw storage.
            return Err(Refusal::new(
                "4012", "repeated match across atom/boolean layouts".to_string(),
            ));
        }
        let float_pair = bound.ty == Ty::F64 && rhs.ty == Ty::F64;
        let (old_float, new_float) = if float_pair {
            (float_literal(old), float_literal(new))
        } else {
            (None, None)
        };
        let float_equal = old_float.zip(new_float)
            .map(|(a, b)| a.to_bits() == b.to_bits());
        let once = if literal(new, &rhs.ty) {
            new.clone()
        } else {
            self.materialize(new, w)
        };
        if bound.ty != rhs.ty || float_equal == Some(false) {
            w.w(&format!("panic({}); // badmatch", self.panic()));
        } else if float_equal.is_none() && old != &once {
            let can_both_be_zero = float_pair
                && ![old_float, new_float].into_iter().flatten().any(|value| value != 0.0);
            if can_both_be_zero {
                self.check_float_with_signed_zero(old, &once, w)?;
            } else {
                w.w(&format!(
                    "if {} != {} {{ panic({}); }}; // badmatch", old, once, self.panic()
                ));
            }
        }
        rhs.code = Code::Str(once);
        Ok(rhs)
    }

    fn check_float_with_signed_zero(
        &mut self,
        old: &str,
        once: &str,
        w: &mut Writer,
    ) -> Result<(), Refusal> {
        // The imported pure f64 contract can be shadowed by a source
        // function in SLA. Never let a match invoke user code by mistake.
        if self.module.funcs.iter().any(|((name, _), _)| name == "sa_math_atan2") {
            return Err(Refusal::new(
                "4012", "source function sa_math_atan2 conflicts with exact float match".to_string(),
            ));
        }
        self.needs_float_match_math = true;
        let panic = self.panic();
        w.open(&format!("if {} != {}", old, once));
        w.w(&format!("panic({}); // badmatch", panic));
        w.else_if(&format!("{} == 0.0", old));
        // For finite f64 terms, only equal numerical zeros can have
        // different bits. OTP 27+ exact matching observes their signs.
        // The existing typed atan2 contract maps ±0 at x = -1 to ±pi,
        // where numeric inequality can distinguish them. SLA 'as' is
        // a numerical conversion, not a bit cast.
        w.w(&format!(
            "if sa_math_atan2({}, -1.0) != sa_math_atan2({}, -1.0) {{ panic({}); }}; // badmatch",
            old, once, panic,
        ));
        w.close();
        Ok(())
    }

    pub fn bind_pattern(
        &mut self,
        pat: &Node,
        val: &Val,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<(), Refusal> {
        match pat {
            Node::Var(v) => {
                if v != "_" {
                    env.insert(v.clone(), val.clone());
                }
                Ok(())
            }
            Node::Int(_) | Node::Float(_) | Node::Atom(_) => Ok(()),
            Node::Tuple(items) => {
                if !matches!(val.ty, Ty::Struct(_)) {
                    return Err(Refusal::new(
                        "4012",
                        "tuple pattern on non-struct value".to_string(),
                    ));
                }
                let mut base = val.code.as_str().to_string();
                if !crate::is_simple_path(&base) {
                    let tmp = self.tmp();
                    w.w(&format!("let {} = {};", tmp, base));
                    base = tmp;
                }
                for (i, item) in items.iter().enumerate() {
                    let mut fv = Val::new(
                        Code::Str(format!("{}.f{}", base, i)),
                        Ty::I64,
                        None,
                    );
                    if let Some(Value::Tuple(sitems)) = &val.statik {
                        fv.statik = sitems.get(i).cloned();
                        fv.ty = match &fv.statik {
                            Some(sv) => type_of_value(sv).unwrap_or(Ty::I64),
                            None => Ty::I64,
                        };
                    }
                    self.bind_pattern(item, &fv, env, w, atoms)?;
                }
                Ok(())
            }
            Node::List { items, tail } => {
                if !matches!(val.ty, Ty::List(_, _)) || matches!(val.statik, Some(Value::Bytes(_))) {
                    return Err(Refusal::new(
                        "4012",
                        "list pattern on non-list value".to_string(),
                    ));
                }
                let (arr, _ln) = match &val.code {
                    Code::Pair(a, l) => (a.clone(), l.clone()),
                    _ => unreachable!(),
                };
                let et = match &val.ty {
                    Ty::List(e, _) => (**e).clone(),
                    _ => unreachable!(),
                };
                for (j, item) in items.iter().enumerate() {
                    let mut ev_ = Val::new(
                        Code::Str(format!("{}[{}]", arr, j)),
                        et.clone(),
                        None,
                    );
                    if let Some(Value::List(sitems)) = &val.statik {
                        ev_.statik = sitems.get(j).cloned();
                    }
                    self.bind_pattern(item, &ev_, env, w, atoms)?;
                }
                if tail.is_some() {
                    return Err(Refusal::new(
                        "4012",
                        "list tail binding not supported here".to_string(),
                    ));
                }
                Ok(())
            }
            Node::Bin { .. } => self.bind_bin_pattern(pat, val, env, w, atoms),
            Node::Str(_) | Node::BinStr(_) => Ok(()),
            _ => Err(Refusal::new(
                "4014",
                format!("unsupported bind pattern {}", pat.kind()),
            )),
        }
    }

    pub fn bind_bin_pattern(
        &mut self,
        pat: &Node,
        val: &Val,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<(), Refusal> {
        let _ = atoms;
        if let Ty::List(_, _) = val.ty {
            // DEF-ESA-DUAL-SLICE-BADMATCH (muse 47680): a binary
            // pattern never matches a list (a string is a char
            // list); BEAM raises badmatch at runtime. The G23
            // extension that read the List Pair array as bytes is
            // abolished. Emit a runtime trap. The binding logic
            // below still runs so later references to the pattern
            // variables compile, but the trap fires first. All
            // callers are match-statement semantics (case clauses
            // refuse Bin
            // patterns earlier), so an unconditional trap is exact.
            // binary2 (muse 48095): a binary literal carries
            // Ty::List array layout but statik=Bytes (e51c19c);
            // it is a true binary, not a list, so no trap.
            if !matches!(val.statik, Some(Value::Bytes(_))) {
                let p = self.panic();
                w.w(&format!("panic({});", p));
            }
            let (arr, ln) = match &val.code {
                Code::Pair(a, l) => (a.clone(), l.clone()),
                _ => unreachable!(),
            };
            let static_bytes: Option<Vec<u8>> = match &val.statik {
                Some(Value::List(items)) => {
                    let mut bs = Vec::new();
                    for it in items {
                        if let Value::Int(n) = it {
                            bs.push(*n as u8);
                        }
                    }
                    Some(bs)
                }
                Some(Value::Bytes(bs)) => Some(bs.clone()),
                _ => None,
            };
            let nbits_total = static_bytes.as_ref().map(|b| b.len() * 8);
            let mut pos: usize = 0;
            let segs = match pat {
                Node::Bin { segs } => segs,
                _ => unreachable!(),
            };
            for seg in segs {
                if let Node::BinStr(s) = seg {
                    pos += s.len() * 8;
                    continue;
                }
                let (e, size, typ) = match seg {
                    Node::BinSeg { e, size, typ } => (e, size, typ),
                    _ => unreachable!(),
                };
                if typ == "binary" {
                    match size {
                        BinSize::None => {
                            let ln_code = format!("({} - {})", ln, pos / 8);
                            let mut sl = Val::new(
                                Code::Slice(arr.clone(), (pos / 8).to_string(), ln_code),
                                Ty::ByteSlice(pos / 8, None),
                                None,
                            );
                            if let Some(sb) = &static_bytes {
                                let rem = sb[pos / 8..].to_vec();
                                sl.statik = Some(Value::List(
                                    rem.iter().map(|b| Value::Int(*b as i64)).collect(),
                                ));
                                sl.ty = Ty::ByteSlice(pos / 8, Some(rem.len()));
                            }
                            if let Node::Var(v) = &**e {
                                if v != "_" {
                                    env.insert(v.clone(), sl);
                                }
                            }
                            pos = nbits_total.unwrap_or(pos);
                        }
                        BinSize::Var(vname) => {
                            let sz = match env.get(vname) {
                                Some(ev_) => match &ev_.statik {
                                    Some(Value::Int(n)) => Some(*n as usize),
                                    _ => None,
                                },
                                None => None,
                            };
                            let nbytes = sz.ok_or_else(|| {
                                Refusal::new(
                                    "4004",
                                    "binary size var unknown".to_string(),
                                )
                            })?;
                            let mut sl = Val::new(
                                Code::Slice(
                                    arr.clone(),
                                    (pos / 8).to_string(),
                                    nbytes.to_string(),
                                ),
                                Ty::ByteSlice(pos / 8, Some(nbytes)),
                                None,
                            );
                            if let Some(sb) = &static_bytes {
                                let end = (pos / 8 + nbytes).min(sb.len());
                                let rem = sb[pos / 8..end].to_vec();
                                sl.statik = Some(Value::List(
                                    rem.iter().map(|b| Value::Int(*b as i64)).collect(),
                                ));
                            }
                            if let Node::Var(v) = &**e {
                                if v != "_" {
                                    env.insert(v.clone(), sl);
                                }
                            }
                            pos += nbytes * 8;
                        }
                        BinSize::Lit(nbytes) => {
                            let nbytes = *nbytes as usize;
                            let mut sl = Val::new(
                                Code::Slice(
                                    arr.clone(),
                                    (pos / 8).to_string(),
                                    nbytes.to_string(),
                                ),
                                Ty::ByteSlice(pos / 8, Some(nbytes)),
                                None,
                            );
                            if let Some(sb) = &static_bytes {
                                let end = (pos / 8 + nbytes).min(sb.len());
                                let rem = sb[pos / 8..end].to_vec();
                                sl.statik = Some(Value::List(
                                    rem.iter().map(|b| Value::Int(*b as i64)).collect(),
                                ));
                            }
                            if let Node::Var(v) = &**e {
                                if v != "_" {
                                    env.insert(v.clone(), sl);
                                }
                            }
                            pos += nbytes * 8;
                        }
                    }
                    continue;
                }
                let size_n: usize = match size {
                    BinSize::None => 8,
                    BinSize::Var(_) => {
                        return Err(Refusal::new(
                            "4004",
                            "variable-size integer segment in bytearray pattern"
                                .to_string(),
                        ));
                    }
                    BinSize::Lit(n) => *n as usize,
                };
                let nbytes = size_n / 8;
                if size_n % 8 != 0 {
                    let byte_idx = pos / 8;
                    let bit_off = pos % 8;
                    let expr = format!(
                        "(({}[{}] / {}) % {})",
                        arr,
                        byte_idx,
                        1usize << (8 - bit_off - size_n),
                        1usize << size_n
                    );
                    if let Node::Var(v) = &**e {
                        if v != "_" {
                            let mut sv: Option<Value> = None;
                            if let Some(sb) = &static_bytes {
                                let mut val_int: i64 = 0;
                                for bit in 0..size_n {
                                    let byte = sb[(pos + bit) / 8];
                                    let b = (byte >> (7 - ((pos + bit) % 8))) & 1;
                                    val_int = (val_int << 1) | (b as i64);
                                }
                                sv = Some(Value::Int(val_int));
                            }
                            env.insert(
                                v.clone(),
                                Val::new(Code::Str(expr), Ty::I64, sv),
                            );
                        }
                    }
                    pos += size_n;
                    continue;
                }
                let expr = if nbytes == 1 {
                    format!("{}[{}]", arr, pos / 8)
                } else {
                    let parts: Vec<String> = (0..nbytes)
                        .map(|i| {
                            format!(
                                "{}[{}] * {}",
                                arr,
                                pos / 8 + i,
                                256usize.pow((nbytes - 1 - i) as u32)
                            )
                        })
                        .collect();
                    format!("({})", parts.join(" + "))
                };
                let mut sv: Option<Value> = None;
                if let Some(sb) = &static_bytes {
                    let end = (pos / 8 + nbytes).min(sb.len());
                    let mut acc: i64 = 0;
                    for b in &sb[pos / 8..end] {
                        acc = (acc << 8) | (*b as i64);
                    }
                    sv = Some(Value::Int(acc));
                }
                if let Node::Var(v) = &**e {
                    if v != "_" {
                        env.insert(v.clone(), Val::new(Code::Str(expr), Ty::I64, sv));
                    }
                }
                pos += size_n;
            }
            return Ok(());
        }
        if val.ty == Ty::Bytes {
            return Err(Refusal::new(
                "4012",
                "binary pattern on Bytes handled by binmatch lowering, not here"
                    .to_string(),
            ));
        }
        Err(Refusal::new(
            "4012",
            "binary pattern on unsupported value".to_string(),
        ))
    }

    pub fn bind_bin_segments(
        &mut self,
        pat: &Node,
        val: &Val,
        env: &mut VEnv,
        w: &mut Writer,
        _atoms: Option<&[(String, i64)]>,
    ) -> Result<(), Refusal> {
        if val.ty != Ty::Bytes {
            return Err(Refusal::new(
                "4012",
                "binary pattern on non-Bytes value".to_string(),
            ));
        }
        let mut pos: usize = 0;
        let segs = match pat {
            Node::Bin { segs } => segs,
            _ => unreachable!(),
        };
        for seg in segs {
            if let Node::BinStr(s) = seg {
                pos += s.len() * 8;
                continue;
            }
            let (e, size, typ) = match seg {
                Node::BinSeg { e, size, typ } => (e, size, typ),
                _ => unreachable!(),
            };
            if typ == "binary" {
                let code = match size {
                    BinSize::None => format!(
                        "bytes_slice(&{}, {}, bytes_len(&{}), 1)",
                        val.code.as_str(),
                        pos / 8,
                        val.code.as_str()
                    ),
                    BinSize::Var(vname) => {
                        let sz = match env.get(vname) {
                            Some(ev_) => Some(ev_.code.as_str().to_string()),
                            None => None,
                        };
                        let sz = sz.ok_or_else(|| {
                            Refusal::new("4004", "binary size var unknown".to_string())
                        })?;
                        format!(
                            "bytes_slice(&{}, {}, {} + {}, 1)",
                            val.code.as_str(),
                            pos / 8,
                            pos / 8,
                            sz
                        )
                    }
                    BinSize::Lit(n) => format!(
                        "bytes_slice(&{}, {}, {}, 1)",
                        val.code.as_str(),
                        pos / 8,
                        pos / 8 + (*n as usize) / 8
                    ),
                };
                if let Node::Var(v) = &**e {
                    if v != "_" {
                        let tmp = self.tmp();
                        w.w(&format!("let {} = {};", tmp, code));
                        env.insert(
                            v.clone(),
                            Val::new(Code::Str(tmp), Ty::Bytes, None),
                        );
                    }
                }
                continue;
            }
            let size_n: usize = match size {
                BinSize::None => 8,
                BinSize::Var(_) => {
                    return Err(Refusal::new(
                        "4004",
                        "variable-size integer segment in binmatch".to_string(),
                    ));
                }
                BinSize::Lit(n) => *n as usize,
            };
            if size_n % 8 != 0 {
                return Err(Refusal::new(
                    "4004",
                    "sub-byte integer segment in binmatch".to_string(),
                ));
            }
            let nbytes = size_n / 8;
            let expr = if nbytes == 1 {
                format!("(bytes_get(&{}, {}) as i64)", val.code.as_str(), pos / 8)
            } else {
                let parts: Vec<String> = (0..nbytes)
                    .map(|i| {
                        format!(
                            "(bytes_get(&{}, {}) as i64) * {}",
                            val.code.as_str(),
                            pos / 8 + i,
                            256usize.pow((nbytes - 1 - i) as u32)
                        )
                    })
                    .collect();
                format!("({})", parts.join(" + "))
            };
            if let Node::Var(v) = &**e {
                if v != "_" {
                    env.insert(v.clone(), Val::new(Code::Str(expr), Ty::I64, None));
                }
            }
            pos += size_n;
        }
        Ok(())
    }

}
