//! Tuple and lists BIF lowerings (split out of bifs.rs, G13
//! C3-C4): tuple_size/1, element/2, lists duplicate/keyfind/
//! member/seq/reverse. The numeric/conv BIFs and the lower_bif
//! dispatcher stay in bifs.rs.

use esa_ast::ty::Ty;
use esa_ast::value::type_of_value;
use esa_ast::{Code, Node, Refusal, Val, Value};
use crate::expr::VEnv;
use crate::Writer;
use crate::Translator;
use crate::bifs::value_to_node;

impl Translator {
    pub(crate) fn lower_tuple_size(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        let n = match &a.ty {
            Ty::TupleVal(items) => items.len() as i64,
            Ty::Res => 2,
            Ty::Struct(sname) => match self.struct_fields(sname) {
                Ok(fields) => fields.len() as i64,
                Err(e) => return Err(e),
            },
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "tuple_size/1 on non-tuple".to_string(),
                ))
            }
        };
        Ok(Val::new(
            Code::Str(n.to_string()),
            Ty::I64,
            Some(Value::Int(n)),
        ))
    }

    pub(crate) fn lower_element(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        // The index must be static (1-based).
        let idx_v = self.lower_expr(&args[0], env, w, atoms, None)?;
        let n = match idx_v.statik {
            Some(Value::Int(n)) => n,
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "element/2 needs a static index".to_string(),
                ))
            }
        };
        let t = self.lower_expr(&args[1], env, w, atoms, None)?;
        let statik_elem = match &t.statik {
            Some(Value::Tuple(items)) => {
                if n < 1 || n as usize > items.len() {
                    return Err(Refusal::new(
                        "4012",
                        "element/2 index out of range".to_string(),
                    ));
                }
                Some(items[(n - 1) as usize].clone())
            }
            _ => None,
        };
        match &t.ty {
            Ty::TupleVal(items) => {
                if n < 1 || n as usize > items.len() {
                    return Err(Refusal::new(
                        "4012",
                        "element/2 index out of range".to_string(),
                    ));
                }
                let et = items[(n - 1) as usize].clone();
                // A 2-tuple whose first slot is an atom is the
                // (tag, payload) pair: its code is a plain pair,
                // not a struct.
                if items.len() == 2 && matches!(items[0], Ty::Atom) {
                    let (tag, payload) = match &t.code {
                        Code::Pair(a, l) => (a.clone(), l.clone()),
                        _ => {
                            return Err(Refusal::new(
                                "4012",
                                "element/2 on non-pair tuple".to_string(),
                            ))
                        }
                    };
                    let code = if n == 1 { tag } else { payload };
                    return Ok(Val::new(Code::Str(code), et, statik_elem));
                }
                let base = self.spill_scalar(&t, w);
                Ok(Val::new(
                    Code::Str(format!("{}.f{}", base, n - 1)),
                    et,
                    statik_elem,
                ))
            }
            Ty::Res => {
                if n < 1 || n > 2 {
                    return Err(Refusal::new(
                        "4012",
                        "element/2 index out of range".to_string(),
                    ));
                }
                let base = self.spill_scalar(&t, w);
                let r = self.tmp();
                if n == 1 {
                    // The tag atom: ok when the Res holds ok, else
                    // error.
                    let ok_c = self.atom_code_global("ok");
                    let err_c = self.atom_code_global("error");
                    w.w(&format!("let {} = {};", r, err_c));
                    w.open(&format!("if {}.ok", base));
                    w.w(&format!("{} = {};", r, ok_c));
                    w.close();
                    Ok(Val::new(Code::Str(r), Ty::Atom, statik_elem))
                } else {
                    w.w(&format!("let {} = {}.err;", r, base));
                    w.open(&format!("if {}.ok", base));
                    w.w(&format!("{} = {}.v;", r, base));
                    w.close();
                    Ok(Val::new(Code::Str(r), Ty::Unknown, statik_elem))
                }
            }
            Ty::Struct(sname) => {
                let fields = self.struct_fields(sname)?;
                if n < 1 || n as usize > fields.len() {
                    return Err(Refusal::new(
                        "4012",
                        "element/2 index out of range".to_string(),
                    ));
                }
                let base = self.spill_scalar(&t, w);
                let (fname, fty) = fields[(n - 1) as usize].clone();
                Ok(Val::new(
                    Code::Str(format!("{}.{}", base, fname)),
                    fty,
                    statik_elem,
                ))
            }
            _ => Err(Refusal::new(
                "4012",
                "element/2 on non-tuple".to_string(),
            )),
        }
    }

    pub(crate) fn lower_lists_duplicate(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        // The count must be static; the element may be dynamic.
        let cnt_v = self.lower_expr(&args[0], env, w, atoms, None)?;
        let n = match cnt_v.statik {
            Some(Value::Int(n)) => n,
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "lists:duplicate/2 needs a static count".to_string(),
                ))
            }
        };
        if n < 0 {
            return Err(Refusal::new(
                "4012",
                "lists:duplicate/2 negative count".to_string(),
            ));
        }
        if n > 256 {
            return Err(Refusal::new(
                "4012",
                "lists:duplicate/2 count too large for emission".to_string(),
            ));
        }
        let e = self.lower_expr(&args[1], env, w, atoms, None)?;
        // Spill the element once: repeating its code N times would
        // repeat any call it contains.
        let code = self.spill_scalar(&e, w);
        let ety = if e.ty == Ty::Unknown {
            match &e.statik {
                Some(sv) => match type_of_value(sv) {
                    Ok(t) => t,
                    Err(e) => return Err(e),
                },
                None => {
                    return Err(Refusal::new(
                        "4011",
                        "lists:duplicate/2 element type unknown".to_string(),
                    ))
                }
            }
        } else {
            e.ty.clone()
        };
        // muse 48588: repeat form (code is a spilled name, so the
        // enumerated form only repeated the name per element).
        let arr = format!("[{}; {}]", code, n);
        let statik = match &e.statik {
            Some(sv) => Some(Value::List(vec![sv.clone(); n as usize])),
            None => None,
        };
        Ok(Val::new(
            Code::Pair(arr, n.to_string()),
            Ty::List(Box::new(ety), n as usize),
            statik,
        ))
    }

    pub(crate) fn lower_lists_member(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let key = self.lower_expr(&args[0], env, w, atoms, None)?;
        let lst = self.lower_expr(&args[1], env, w, atoms, None)?;
        let (arr, ln, et, _) = match self.as_list_pair(&lst, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    "lists:member/2 on non-list".to_string(),
                ))
            }
        };
        let arr = self.materialize(&arr, w);
        if !matches!(et, Ty::I64 | Ty::F64 | Ty::Bool | Ty::Atom)
            || key.ty != et
        {
            return Err(Refusal::new(
                "4012",
                "lists:member/2 needs scalar elements of the key type".to_string(),
            ));
        }
        let k = self.spill_scalar(&key, w);
        let found = self.tmp();
        let idx = self.tmp();
        w.w(&format!("let {} = false;", found));
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, ln));
        w.open(&format!("if {}[{}] == {}", arr, idx, k));
        w.w(&format!("{} = true;", found));
        w.close();
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        Ok(Val::new(Code::Str(found), Ty::Bool, None))
    }

    pub(crate) fn lower_lists_seq(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        // Both bounds must be static (a var bound to a static int
        // counts); the list itself is built literally.
        let a = self.lower_expr(&args[0], env, w, atoms, None)?;
        let b = self.lower_expr(&args[1], env, w, atoms, None)?;
        let (lo, hi) = match (&a.statik, &b.statik) {
            (Some(Value::Int(x)), Some(Value::Int(y))) => (*x, *y),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "lists:seq/2 needs static bounds".to_string(),
                ))
            }
        };
        if hi < lo || hi - lo + 1 > 1024 {
            return Err(Refusal::new(
                "4012",
                "lists:seq/2 range too large for emission".to_string(),
            ));
        }
        let vals: Vec<Value> = (lo..=hi).map(Value::Int).collect();
        let node = value_to_node(&Value::List(vals)).unwrap();
        self.lower_expr(&node, env, w, atoms, None)
    }

    pub(crate) fn lower_lists_reverse(
        &mut self,
        args: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let lst = self.lower_expr(&args[0], env, w, atoms, None)?;
        let (arr, ln, et, n) = match self.as_list_pair(&lst, w) {
            Some(p) => p,
            None => {
                return Err(Refusal::new(
                    "4012",
                    "lists:reverse/1 on non-list".to_string(),
                ))
            }
        };
        let arr = self.materialize(&arr, w);
        let zero = self.zero_lit(&et);
        let out = self.tmp();
        let idx = self.tmp();
        w.w(&format!(
            "let {} = {};",
            out,
            crate::nest_pair::repeat_array(&zero, n)
        ));
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, ln));
        w.w(&format!(
            "{}[{}] = {}[{} - 1 - {}];",
            out, idx, arr, ln, idx
        ));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        let statik = match &lst.statik {
            Some(Value::List(items)) => Some(Value::List(
                items.iter().rev().cloned().collect(),
            )),
            _ => None,
        };
        Ok(Val::new(
            Code::Pair(out, ln),
            Ty::List(Box::new(et), n),
            statik,
        ))
    }
}
