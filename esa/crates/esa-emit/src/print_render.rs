//! G43: static value rendering for print, split out of print.rs
//! (700-line file cap). Pure move of render_list_value,
//! render_static, render_tuple_value, render_list_static and
//! render_bytes_value; no behavior change. G43 (B): the list
//! print arm in render_list_static also accepts HeteroList values
//! (flat i64 array, same layout as uniform lists).
use crate::expr::VEnv;
use crate::{is_simple_path, Translator, Writer};
use esa_ast::value::{render_erlang, Env};
use esa_ast::{Code, Node, Refusal, Ty, Val, Value};

impl Translator {
    pub(crate) fn render_list_value(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
        eval_env: Option<&Env>,
    ) -> Result<(String, Vec<String>), Refusal> {
        let mut static_v: Option<Value> = None;
        if let Some(eenv) = eval_env {
            let mut eenv2 = eenv.clone();
            static_v = self.ev.ev(node, &mut eenv2).ok();
        }
        if let Some(Value::List(items)) = &static_v {
            if !items.is_empty()
                && items.iter().all(|x| {
                    matches!(x, Value::Int(n) if (32..=126).contains(n))
                })
            {
                let mut s: String = items
                    .iter()
                    .map(|x| match x {
                        Value::Int(n) => (*n as u8) as char,
                        _ => '?',
                    })
                    .collect();
                s = s.replace('\\', "\\\\").replace('"', "\\\"");
                self.evaluate_folded_calls(node, env, w, Some(&info.atom_codes))?;
                return Ok(self.route_static_frag(format!("\\\"{}\\\"", s), Vec::new()));
            }
        }
        let atoms = info.atom_codes.clone();
        let v = self.lower_expr(node, env, w, Some(&atoms), None)?;
        if static_v.is_none() {
            return Err(Refusal::new(
                "4013",
                "dynamic list print not supported".to_string(),
            ));
        }
        self.render_static(&v, static_v.as_ref().unwrap(), node, env, w, info)
    }

    /// G50 (A2): route a fully-static fragment containing a literal
    /// `{}` through a `{}` placeholder with the fragment as a string
    /// argument. sa println splits the format string on `{}` and
    /// drops segments without a matching argument, so a literal `{}`
    /// sequence in folded text would be eaten (and swallow following
    /// text). The fragment is already escaped for a .sla string
    /// literal, so it is wrapped in quotes as-is. Only call on
    /// fragments with no dynamic `{}` placeholders (codes empty);
    /// dynamic placeholders pass through untouched, and a routed
    /// fragment keeps the invariant (one `{}` per code) for parents.
    pub(crate) fn route_static_frag(
        &self,
        frag: String,
        codes: Vec<String>,
    ) -> (String, Vec<String>) {
        if codes.is_empty() && frag.contains("{}") {
            ("{}".to_string(), vec![format!("\"{}\"", frag)])
        } else {
            (frag, codes)
        }
    }

    pub(crate) fn render_static(
        &mut self,
        v: &Val,
        static_v: &Value,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
    ) -> Result<(String, Vec<String>), Refusal> {
        // G13 (K2): a map value (MapOut out-struct) prints as
        // #{K => V, ...} from its static pair list, never as the
        // underlying assoc-list.
        if self.is_map_out_ty(&v.ty) {
            let (frag, codes) = self.render_map_value(v, static_v, node, env, w, info)?;
            return Ok(self.route_static_frag(frag, codes));
        }
        match static_v {
            // G46: a Tri return triple prints by projection — the
            // static value says which form it is (Int -> .i slot,
            // Float -> .f slot). A static Atom already prints its
            // literal name below, so only Int/Float project here.
            Value::Int(_) if self.is_tri_out(v) => Ok((
                "{}".to_string(),
                vec![format!("{}.i", v.code.as_str())],
            )),
            Value::Float(_) if self.is_tri_out(v) => Ok((
                "{}".to_string(),
                vec![format!("{}.f", v.code.as_str())],
            )),
            // G47 (C): a Dual return triple prints its float
            // slot the same way (m_dp_mix). No Int arm: a Dual
            // has no int form.
            Value::Float(_) if self.is_dual_out(v) => Ok((
                "{}".to_string(),
                vec![format!("{}.f", v.code.as_str())],
            )),
            Value::Int(_) => Ok(("{}".to_string(), vec![v.code.as_str().to_string()])),
            Value::Float(_) => Ok(("{}".to_string(), vec![v.code.as_str().to_string()])),
            Value::Atom(name) => {
                if matches!(node, Node::Call { .. }) {
                    let tmp = self.tmp();
                    w.w(&format!("let {} = {};", tmp, v.code.as_str()));
                }
                Ok((name.clone(), Vec::new()))
            }
            Value::Tuple(_) => self.render_tuple_value(v, static_v, node, env, w, info),
            Value::List(_) => self.render_list_static(v, static_v, node, env, w, info),
            Value::Bytes(_) => self.render_bytes_value(v, static_v, env, w),
            Value::Map(_) | Value::Fun(_, _, _) => Err(Refusal::new(
                "4012",
                format!("cannot render static value {:?}", static_v),
            )),
        }
    }

    pub(crate) fn render_tuple_value(
        &mut self,
        v: &Val,
        static_v: &Value,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
    ) -> Result<(String, Vec<String>), Refusal> {
        let items = match static_v {
            Value::Tuple(items) => items,
            _ => unreachable!(),
        };
        let mut v = v.clone();
        if let Ty::Res = v.ty {
            v.ty = Ty::Struct("Res".to_string());
        }
        if let Ty::Struct(sname) = &v.ty {
            let sname = sname.clone();
            let fields = self.struct_fields(&sname)?;
            if fields.len() == 3 && fields[0].0 == "ok" {
                if items[0] == Value::Atom("ok".to_string()) {
                    let (f, c) = self.render_static(
                        &Val::new(
                            Code::Str(format!("{}.v", v.code.as_str())),
                            Ty::I64,
                            Some(items[1].clone()),
                        ),
                        &items[1],
                        node,
                        env,
                        w,
                        info,
                    )?;
                    let (f, c) = self.route_static_frag(f, c);
                    return Ok((format!("{{ok,{}}}", f), c));
                }
                if items[0] == Value::Atom("error".to_string()) {
                    let (f, c) = self.render_static(
                        &Val::new(
                            Code::Str(format!("{}.err", v.code.as_str())),
                            Ty::I64,
                            Some(items[1].clone()),
                        ),
                        &items[1],
                        node,
                        env,
                        w,
                        info,
                    )?;
                    let (f, c) = self.route_static_frag(f, c);
                    return Ok((format!("{{error,{}}}", f), c));
                }
                return Err(Refusal::new(
                    "4012",
                    "bad Res first element".to_string(),
                ));
            }
            if fields.len() == 2 && fields[0].0 == "tag" {
                let (f, c) = self.render_static(
                    &Val::new(
                        Code::Str(format!("{}.v", v.code.as_str())),
                        Ty::I64,
                        Some(items[1].clone()),
                    ),
                    &items[1],
                    node,
                    env,
                    w,
                    info,
                )?;
                let (f, c) = self.route_static_frag(f, c);
                let tag_atom = match &items[0] {
                    Value::Atom(a) => a.clone(),
                    _ => "?".to_string(),
                };
                return Ok((format!("{{{},{}}}", tag_atom, f), c));
            }
            let mut parts: Vec<String> = Vec::new();
            let mut codes: Vec<String> = Vec::new();
            for (i, it) in items.iter().enumerate() {
                let ft = fields
                    .get(i)
                    .map(|(_, t)| t.clone())
                    .unwrap_or(Ty::I64);
                let fv = Val::new(
                    Code::Str(format!("{}.f{}", v.code.as_str(), i)),
                    ft,
                    Some(it.clone()),
                );
                let (f, c) = self.render_static(&fv, it, node, env, w, info)?;
                let (f, c) = self.route_static_frag(f, c);
                parts.push(f);
                codes.extend(c);
            }
            return Ok((format!("{{{}}}", parts.join(",")), codes));
        }
        // The fragment is embedded in a println string literal:
        // escape it for that literal (a tuple holding a char list
        // renders with quotes, e.g. {a,"hi"}).
        let txt = render_erlang(static_v)?
            .replace('\\', "\\\\")
            .replace('"', "\\\"");
        if matches!(node, Node::Call { .. }) {
            // A Pair code (a (tag, payload) tuple) has no plain
            // string form; its value is printed from the static
            // value, so there is nothing to bind.
            if let Code::Str(code) = &v.code {
                let tmp = self.tmp();
                w.w(&format!("let {} = {};", tmp, code));
            }
        }
        Ok(self.route_static_frag(txt, Vec::new()))
    }

    pub(crate) fn render_list_static(
        &mut self,
        v: &Val,
        static_v: &Value,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &esa_ast::FnInfo,
    ) -> Result<(String, Vec<String>), Refusal> {
        let items = match static_v {
            Value::List(items) => items,
            _ => unreachable!(),
        };
        if !items.is_empty()
            && items
                .iter()
                .all(|x| matches!(x, Value::Int(n) if (32..=126).contains(n)))
        {
            let mut s: String = items
                .iter()
                .map(|x| match x {
                    Value::Int(n) => (*n as u8) as char,
                    _ => '?',
                })
                .collect();
            s = s.replace('\\', "\\\\").replace('"', "\\\"");
            return Ok(self.route_static_frag(format!("\\\"{}\\\"", s), Vec::new()));
        }
        let arr: String = if matches!(v.ty, Ty::Struct(_)) {
            let code = v.code.as_str().to_string();
            format!("{}.vals", self.materialize(&code, w))
        } else if matches!(v.ty, Ty::List(_, _) | Ty::HeteroList(_)) {
            let arr0 = match &v.code {
                Code::Pair(a, _) => a.clone(),
                _ => v.code.as_str().to_string(),
            };
            self.materialize(&arr0, w)
        } else {
            return Err(Refusal::new(
                "4013",
                "list print on non-list value".to_string(),
            ));
        };
        let mut parts: Vec<String> = Vec::new();
        let mut codes: Vec<String> = Vec::new();
        for (i, it) in items.iter().enumerate() {
            // G13: a non-scalar element (a nested list, tuple or
            // bytes — e.g. the tokens of string:tokens/2) has no
            // runtime array slot: its array holds only scalars.
            // Render it purely from its static value instead of
            // indexing the array.
            if matches!(
                it,
                Value::List(_) | Value::Tuple(_) | Value::Bytes(_)
            ) {
                // The fragment is embedded in a println string
                // literal: escape it for that literal (a nested
                // char list renders with quotes, e.g. "a").
                let f = render_erlang(it)?
                    .replace('\\', "\\\\")
                    .replace('"', "\\\"");
                let (f, c) = self.route_static_frag(f, Vec::new());
                parts.push(f);
                codes.extend(c);
                continue;
            }
            let ev = Val::new(
                Code::Str(format!("{}[{}]", arr, i)),
                Ty::I64,
                Some(it.clone()),
            );
            let (f, c) = self.render_static(&ev, it, node, env, w, info)?;
            let (f, c) = self.route_static_frag(f, c);
            parts.push(f);
            codes.extend(c);
        }
        Ok((format!("[{}]", parts.join(",")), codes))
    }

    pub(crate) fn render_bytes_value(
        &mut self,
        v: &Val,
        static_v: &Value,
        _env: &mut VEnv,
        w: &mut Writer,
    ) -> Result<(String, Vec<String>), Refusal> {
        // G52 (A2/A3): render Bytes from the static value except
        // for a struct field access, which keeps the old bytes_get
        // form below. A binary literal lowers to Code::Slice, and
        // as_str() on it panics (A2 — a compiler crash, not the
        // registered 4013); a BL-returned Bytes (a call result such
        // as `f(t2)`, or a plain variable) printed only its first
        // byte via bytes_get (A3 — 97 instead of `<<"a">>`).
        // render_erlang gives the BEAM spelling (`<<"abc">>` for
        // printable bytes, `<<97,98,99>>` otherwise); the fragment
        // is escaped for the .sla string literal and routed like
        // other static fragments (a `{}` inside the bytes travels
        // as an argument). A field access (a simple path containing
        // `.`, e.g. `t13.f2`) keeps the old bytes_get form: c_bits
        // pins it (the G4 gap golden expects the payload as
        // 104,101,108,108,111, and its .sla must stay byte-identical
        // to the Python baseline), and a struct field is part of a
        // larger value, not a standalone Bytes. Reached only with a
        // known static Bytes value (the dynamic path refuses 4013
        // in render_print_arg), so the static rendering is always
        // the true value.
        let use_static = match &v.code {
            Code::Slice(..) => true,
            Code::Pair(..) => true,
            Code::Str(s) => !is_simple_path(s) || !s.contains('.'),
        };
        if use_static {
            let txt = render_erlang(static_v)?
                .replace('\\', "\\\\")
                .replace('"', "\\\"");
            return Ok(self.route_static_frag(txt, Vec::new()));
        }
        let bs = match static_v {
            Value::Bytes(bs) => bs,
            _ => unreachable!(),
        };
        let mut code = v.code.as_str().to_string();
        let simple = !code.is_empty()
            && (code.chars().next().unwrap().is_ascii_alphabetic()
                || code.starts_with('_'))
            && code
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !simple {
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, code));
            code = tmp;
        }
        let codes: Vec<String> = (0..bs.len())
            .map(|i| format!("(bytes_get(&{}, {}) as i64)", code, i))
            .collect();
        let frag = vec!["{}"; bs.len()].join(",");
        Ok((frag, codes))
    }

}
