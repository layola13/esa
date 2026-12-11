//! Pattern binding (mirrors Python _bind_pattern/
//! _bind_bin_pattern/_bind_bin_segments).
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::value::{ type_of_value };
use esa_ast::{ BinSize, Code, Node, Refusal, Ty, Val, Value };

impl Translator {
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
                if !matches!(val.ty, Ty::List(_, _)) {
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
            let p = self.panic();
            w.w(&format!("panic({});", p));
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
