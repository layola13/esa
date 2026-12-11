//! Statement + return lowering (lower_stmt, lower_return, ret_code,
//! lower_return_value, build_return_struct). Split out of fnlower.rs
//! (700-line file cap).
use crate::expr::VEnv;
use crate::{ Translator, Writer };
use esa_ast::{Code, FnInfo, Node, Refusal, Ty, Val, Value};
use std::collections::HashMap;

impl Translator {
    pub fn lower_stmt(
        &mut self,
        stmt: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        dual: &HashMap<String, String>,
    ) -> Result<(), Refusal> {
        if let Node::Match { pat, expr } = stmt {
            // G7 item B: receive-as-value in an mb-client function:
            // the mailbox is the caller's mb (mb_caller_var), and the
            // receive does not wait (a client cannot drive rounds,
            // and no new message can arrive while main is inside the
            // client call). In main/0 this arm is not reached
            // (lower_main_stmt handles receive-value matches first),
            // and mb_in_main guards against it.
            if let Node::Receive { clauses, after } = &**expr {
                if !self.mb_in_main {
                    if let Some(mbvar) = self.mb_caller_var.clone() {
                        let v = self.lower_mb_receive_value(
                            clauses, after, env, w, info, dual, &mbvar, false,
                        )?;
                        let atoms = info.atom_codes.clone();
                        self.match_value(pat, v, env, w, Some(&atoms))?;
                        return Ok(());
                    }
                }
            }
            if let Node::Case { .. } = &**expr {
                // G14 (C6): case in value position as a match RHS.
                let v = self.lower_case_value(expr, env, w, info, dual)?;
                let atoms = info.atom_codes.clone();
                self.match_value(pat, v, env, w, Some(&atoms))?;
                return Ok(());
            }
            let atoms = info.atom_codes.clone();
            let v = self.lower_match_rhs(pat, expr, env, w, Some(&atoms))?;
            self.match_value(pat, v, env, w, Some(&atoms))?;
            return Ok(());
        }
        if let Node::Call { module, name, .. } = stmt {
            if module.as_deref() == Some("io") && name == "format" {
                self.lower_print_stmt(stmt, env, w, info, None)?;
                return Ok(());
            }
        }
        if let Node::Case { .. } = stmt {
            self.lower_case_stmt(stmt, env, w, info, dual)?;
            return Ok(());
        }
        if let Node::Send { .. } = stmt {
            let atoms = info.atom_codes.clone();
            self.lower_expr(stmt, env, w, Some(&atoms), None)?;
            return Ok(());
        }
        if let Node::Receive { clauses, after } = stmt {
            if self.mb_uses {
                if self.mb_in_main {
                    self.lower_mb_receive_main(clauses, after, env, w, info, dual)?;
                } else {
                    return Err(Refusal::new(
                        "3003",
                        "receive in non-main function not supported when module uses mailboxes"
                            .to_string(),
                    ));
                }
                return Ok(());
            }
            if after.is_some() {
                // A receive with `after` in a client/scalar function:
                // the parser accepts it (Stage 1) but collect_mb only
                // scans main/servers, so this module is not an mb
                // module. Refuse loudly instead of silently dropping
                // the after (3003).
                return Err(Refusal::new(
                    "3003",
                    "receive with after outside mailbox subset".to_string(),
                ));
            }
            if clauses.len() != 1 {
                return Err(Refusal::new(
                    "3002",
                    "multi-clause receive outside sim subset".to_string(),
                ));
            }
            for st in &clauses[0].body {
                self.lower_stmt(st, env, w, info, dual)?;
            }
            return Ok(());
        }
        let atoms = info.atom_codes.clone();
        let v = self.lower_expr(stmt, env, w, Some(&atoms), None)?;
        if matches!(stmt, Node::Call { .. }) {
            w.w(&format!("{};", v.code.as_str()));
        }
        Ok(())
    }

    /// G7 item B: an mb-client returns MbRet { v, mb } (the received
    /// i64 value plus the updated caller mailbox), so every return in
    /// such a function wraps its i64 value code. Other functions
    /// return the code unchanged. The mailbox parameter is named
    /// "mb_caller" in every mb-client (scalar and actor_client).
    pub(crate) fn mb_ret_wrap(&self, info: &FnInfo, code: &str) -> String {
        if self.mb_clients.contains(&info.key) {
            format!("MbRet {{ v: {}, mb: mb_caller }}", code)
        } else {
            code.to_string()
        }
    }

    pub(crate) fn lower_return(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        dual: &HashMap<String, String>,
    ) -> Result<(), Refusal> {
        if let Node::Case { .. } = node {
            self.lower_case_return(node, env, w, info, dual)?;
            return Ok(());
        }
        if let Node::Match { pat, expr } = node {
            let atoms = info.atom_codes.clone();
            let v = if let Node::Case { .. } = &**expr {
                // G14 (C6): case in value position as a match RHS.
                self.lower_case_value(expr, env, w, info, dual)?
            } else {
                self.lower_match_rhs(pat, expr, env, w, Some(&atoms))?
            };
            let v = self.match_value(pat, v, env, w, Some(&atoms))?;
            let code = self.ret_code(&v, info, w)?;
            let code = self.mb_ret_wrap(info, &code);
            w.w(&format!("return {};", code));
            return Ok(());
        }
        let code = self.lower_return_value(node, env, w, info, dual)?;
        let code = self.mb_ret_wrap(info, &code);
        w.w(&format!("return {};", code));
        Ok(())
    }

    pub(crate) fn ret_code(
        &mut self,
        v: &Val,
        info: &FnInfo,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        let scheme = info.out_scheme.clone().unwrap_or_else(|| "scalar".to_string());
        // G11 Item 5: a function ending in `Var = <list expr>`
        // returns the out-struct, built from the bound pair.
        if scheme == "list" {
            return self.build_list_return_struct(v, info, w);
        }
        if matches!(scheme.as_str(), "res" | "tagged" | "plain") {
            return Ok(v.code.as_str().to_string());
        }
        if scheme == "atom" {
            if let Some(Value::Atom(a)) = &v.statik {
                // G11 Item 2: a boolean function renders true/false
                // literally, not as atom codes.
                if info.ret_type == Some(Ty::Bool) && (a == "true" || a == "false") {
                    return Ok(a.clone());
                }
                if let Some((_, c)) = info.atom_codes.iter().find(|(n, _)| n == a) {
                    return Ok(c.to_string());
                }
            }
            return Ok(v.code.as_str().to_string());
        }
        // G25/G46: a Dual/Tri return builds the out-struct
        // triple from the lowered value instead of coercing
        // (coerce has no Dual/Tri arm — the triple needs the
        // out-struct name from info).
        if matches!(scheme.as_str(), "dual" | "tri") {
            return self.build_dual_return_struct(v, info, w);
        }
        if let Some(rt) = &info.ret_type {
            let rt = rt.clone();
            // G19 (Item 1): a boolean-valued helper whose traced
            // return is Atom (the evaluator types true/false as
            // atoms, and the shape analysis cannot see that a call
            // like maps:is_key returns one) converts to the atom
            // code: the SLA value is an i64 code, not a bool
            // literal. The conversion is emitted here (a temp plus
            // an if), because coerce takes &self and cannot mint
            // atom codes.
            if v.ty == Ty::Bool && rt == Ty::Atom {
                let tc = self.atom_code_global("true");
                let fc = self.atom_code_global("false");
                let t = self.tmp();
                w.w(&format!("let {} = {};", t, fc));
                w.open(&format!("if {}", v.code.as_str()));
                w.w(&format!("{} = {};", t, tc));
                w.close();
                return Ok(t);
            }
            return Ok(self.coerce(v, &rt)?.code.as_str().to_string());
        }
        Ok(v.code.as_str().to_string())
    }

    /// Build the out-struct triple {is_float, i, f} for a Dual
    /// return (G25) from a lowered scalar value. A Float value is
    /// (true, 0, f); an Atom value is (false, code, 0.0); a Bool
    /// value is an atom (true/false) and converts to its atom code
    /// via the G19 temp-plus-if pattern. Anything else refuses
    /// 4011 — a Dual return cannot carry it (an Int clause would
    /// have joined the trace to F64, so an Int here means the
    /// trace missed a clause; refuse rather than conflate it with
    /// a float in the flag).
    pub(crate) fn build_dual_return_struct(
        &mut self,
        v: &Val,
        info: &FnInfo,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        // G46: a Tri return builds {is_int, i, f} instead — see
        // build_tri_return_struct (stmt_tri.rs). One builder per
        // scheme; both return paths call this entry point.
        if info.out_scheme.as_deref() == Some("tri") {
            return self.build_tri_return_struct(v, info, w);
        }
        let out_name = info.out_struct.clone().ok_or_else(|| {
            Refusal::new("4012", "dual return without out struct".to_string())
        })?;
        if v.ty == Ty::Bool {
            let tc = self.atom_code_global("true");
            let fc = self.atom_code_global("false");
            let t = self.tmp();
            w.w(&format!("let {} = {};", t, fc));
            w.open(&format!("if {}", v.code.as_str()));
            w.w(&format!("{} = {};", t, tc));
            w.close();
            return Ok(format!(
                "{} {{ is_float: false, i: {}, f: 0.0 }}",
                out_name, t
            ));
        }
        let (flag, i, f) = match &v.ty {
            Ty::F64 => (
                "true".to_string(),
                "0".to_string(),
                v.code.as_str().to_string(),
            ),
            Ty::Atom => (
                "false".to_string(),
                v.code.as_str().to_string(),
                "0.0".to_string(),
            ),
            Ty::Dual => {
                // G45: a pure-trace Dual value returns as the
                // out-struct triple as-is — the flag isfa_
                // travels unchanged with the int/float slots; only
                // an isfa_ flag qualifies, any other Dual form
                // keeps the 4011 refusal below.
                let Code::Str(flag) = &v.code else {
                    return Err(Refusal::new(
                        "4011",
                        format!("cannot return {:?} as dual value", v.ty),
                    ));
                };
                let Some(nm) = flag.strip_prefix("isfa_") else {
                    return Err(Refusal::new(
                        "4011",
                        format!("cannot return {:?} as dual value", v.ty),
                    ));
                };
                (
                    flag.to_string(),
                    Self::dual_int_name(nm),
                    Self::dual_float_name(nm),
                )
            }
            _ => {
                return Err(Refusal::new(
                    "4011",
                    format!("cannot return {:?} as dual value", v.ty),
                ));
            }
        };
        Ok(format!(
            "{} {{ is_float: {}, i: {}, f: {} }}",
            out_name, flag, i, f
        ))
    }

    /// Build the out-struct `{vals, n}` for a list-returning scalar
    /// function (G11 Item 5) from a lowered (array, length) pair.
    /// The array is ALWAYS copied into a fresh array of the out
    /// size — never aliased. The source may be a temp holding
    /// another call's out-struct (`.vals`): aliasing it would give
    /// two owners of one array, and both temps dropping frees it
    /// twice (measured 2026-12-01 18:26 CST: bubble/strcat/wordfreq
    /// exe aborted rc=134 "double free or corruption"). A larger
    /// source array, a non-list value, or an element-type mismatch
    /// refuses loudly — never a panic, never a silent truncation.
    pub(crate) fn build_list_return_struct(
        &mut self,
        v: &Val,
        info: &FnInfo,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        let out_name = info.out_struct.clone().ok_or_else(|| {
            Refusal::new("4012", "list return without out struct".to_string())
        })?;
        let fields = self.struct_fields(&out_name)?;
        let (vet, n) = match &fields[0].1 {
            Ty::List(e, n) => ((**e).clone(), *n),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "list return struct has no list vals field".to_string(),
                ))
            }
        };
        let (arr, ln) = match &v.code {
            Code::Pair(a, l) => (a.clone(), l.clone()),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "list return value is not an array pair".to_string(),
                ))
            }
        };
        let (vet2, m) = match &v.ty {
            Ty::List(e, n) => ((**e).clone(), *n),
            // G42 (A2): a flat hetero return is a flat i64 array
            // of the position count; the out-struct's vals field
            // is List(I64, n), so the element type is I64.
            Ty::HeteroList(tys) => (Ty::I64, tys.len()),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "list return value is not a list".to_string(),
                ))
            }
        };
        if vet2 != vet
            // G19 (Item 1): atoms are stored as i64 codes, so an
            // I64 lowered element and an Atom traced element are
            // the same representation (maps:keys returns atom keys
            // stored as codes, while the trace types them Atom).
            && !matches!((&vet2, &vet), (Ty::I64, Ty::Atom) | (Ty::Atom, Ty::I64))
        {
            return Err(Refusal::new(
                "4011",
                "list return element type mismatch".to_string(),
            ));
        }
        if m > n {
            return Err(Refusal::new(
                "4011",
                "list return larger than out struct".to_string(),
            ));
        }
        let tmp = self.tmp();
        // G19 (Item 1): a pair-struct element (maps:to_list) needs
        // a zero pair struct, not the "0" zero_lit gives for any
        // non-F64/Bool type — "0" would make the out array [i64; n]
        // and the struct copy fail the SLA type check.
        // G26 (A): the zero must match the element type. Bytes
        // elements initialise to bytes_new(), not "0" (zero_lit
        // gives "0" for every non-F64/Bool type, which makes the
        // out array [i64; n] and the struct copy fail the SLA type
        // check). A List element is a zero inner array of the same
        // form — this also repairs the static keys/values return,
        // which emitted an ill-typed [i64; n] temp before.
        let zero = match &vet {
            Ty::Struct(s) => {
                let fields = self.struct_fields(s)?;
                if fields.len() == 2 && fields[0].0 == "k" && fields[1].0 == "v" {
                    self.zero_map_pair(s)?
                } else {
                    self.zero_lit(&vet)
                }
            }
            Ty::Bytes => "bytes_new()".to_string(),
            Ty::List(inner, m) => {
                // G34: the inner zero must itself be an array when
                // the element is a nested list (zero_lit gives "0"
                // for any List); zero_array recurses to any depth.
                let izero = crate::nest_pair::zero_array(inner);
                format!("[{}]", vec![izero; *m].join(", "))
            }
            // G38 (B1): a hetero element zeroes per position
            // (zero_lit gives "0", which makes the out array
            // [i64; n] and the struct copy fail the SLA type
            // check -- mk(a,1) was TypeMismatch in mk).
            Ty::HeteroList(_) => crate::nest_pair::zero_array(&vet),
            _ => self.zero_lit(&vet),
        };
        let zeros: Vec<String> = (0..n).map(|_| zero.clone()).collect();
        w.w(&format!("let {} = [{}];", tmp, zeros.join(", ")));
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, ln));
        w.w(&format!("{}[{}] = {}[{}];", tmp, idx, arr, idx));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        // G34: a nested-list return carries its inner lengths in
        // the out-struct `lens` fields, copied from the returned
        // value's shape (never aliased: the out-struct owns them).
        // A nested return without a threaded shape refuses loudly
        // rather than emitting a struct literal with a missing field.
        let has_lens = fields.len() > 2 && fields[2].0.starts_with("lens");
        let mut inits = format!("vals: {}, n: {}", tmp, ln);
        if has_lens {
            let shape = v
                .shape
                .as_ref()
                .filter(|s| matches!(s, esa_ast::RuntimeShape::List { .. }))
                .ok_or_else(|| {
                    Refusal::new(
                        "4012",
                        "nested list return without threaded inner lengths"
                            .to_string(),
                    )
                })?;
            let mut level = 1;
            for (fname, fty) in fields.iter().skip(2) {
                if !fname.starts_with("lens") {
                    continue;
                }
                let src_ty =
                    crate::nest_pair::lens_array_ty(&v.ty, level).ok_or_else(|| {
                        Refusal::new(
                            "4012",
                            "nested list return without threaded inner lengths"
                                .to_string(),
                        )
                    })?;
                let src = crate::nest_pair::shape_lens_at(shape, level)
                    .ok_or_else(|| {
                        Refusal::new(
                            "4012",
                            "nested list return without threaded inner lengths"
                                .to_string(),
                        )
                    })?;
                let copied = self.copy_lens_array(&src, &src_ty, fty, w);
                inits.push_str(&format!(", {}: {}", fname, copied));
                level += 1;
            }
        }
        Ok(format!("{} {{ {} }}", out_name, inits))
    }

    pub(crate) fn lower_return_value(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        dual: &HashMap<String, String>,
    ) -> Result<String, Refusal> {
        let _ = dual;
        let scheme = info.out_scheme.clone().unwrap_or_else(|| "scalar".to_string());
        let atoms = info.atom_codes.clone();
        if let Node::Tuple(_) = node {
            if matches!(scheme.as_str(), "res" | "tagged" | "plain") {
                return self.build_return_struct(node, env, w, info, Some(&atoms));
            }
            if scheme == "scalar" {
                return Err(Refusal::new(
                    "4012",
                    "tuple return in scalar function".to_string(),
                ));
            }
        }
        if let Node::Atom(a) = node {
            if matches!(scheme.as_str(), "tagged" | "atom") {
                // G11 Item 2: a boolean function renders true/false
                // literally, not as atom codes.
                if scheme == "atom"
                    && info.ret_type == Some(Ty::Bool)
                    && (a == "true" || a == "false")
                {
                    return Ok(a.clone());
                }
                let code = info
                    .atom_codes
                    .iter()
                    .find(|(n, _)| n == a)
                    .map(|(_, c)| *c)
                    .unwrap_or(0);
                if scheme == "tagged" {
                    return Ok(format!(
                        "{} {{ tag: {}, v: 0 }}",
                        info.out_struct.as_ref().unwrap(),
                        code
                    ));
                }
                return Ok(code.to_string());
            }
        }
        // G11 Item 5: a list-returning function lowers its return
        // expression against the list type (so literals are padded
        // to the out size), then builds the out-struct from the
        // resulting pair instead of coercing (which cannot turn a
        // pair into a struct, and whose as_str() panicked).
        let want = if scheme == "list" {
            self.list_ret_want(info)
        } else {
            self.ret_want(info)
        };
        let mut v = self.lower_expr(node, env, w, Some(&atoms), want.as_ref())?;
        if scheme == "list" {
            return self.build_list_return_struct(&v, info, w);
        }
        // G18 (K1): a map-returning function copies its MapOut
        // into the out MapOut (see build_map_return_struct).
        if scheme == "map" {
            return self.build_map_return_struct(&v, info, w);
        }
        // G25/G46: a Dual/Tri return builds the out-struct
        // triple from the lowered value instead of coercing
        // (coerce has no Dual/Tri arm — the triple needs the
        // out-struct name from info).
        if matches!(scheme.as_str(), "dual" | "tri") {
            return self.build_dual_return_struct(&v, info, w);
        }
        if let Some(rt) = &info.ret_type {
            let rt = rt.clone();
            // G19 (Item 1): a boolean-valued helper whose traced
            // return is Atom (the evaluator types true/false as
            // atoms, and the shape analysis cannot see that a call
            // like maps:is_key returns one) converts to the atom
            // code: the SLA value is an i64 code, not a bool
            // literal. (Same conversion as ret_code above, for the
            // plain-expression return path.)
            if v.ty == Ty::Bool && rt == Ty::Atom {
                let tc = self.atom_code_global("true");
                let fc = self.atom_code_global("false");
                let t = self.tmp();
                w.w(&format!("let {} = {};", t, fc));
                w.open(&format!("if {}", v.code.as_str()));
                w.w(&format!("{} = {};", t, tc));
                w.close();
                return Ok(t);
            }
            v = self.coerce(&v, &rt)?;
        }
        Ok(v.code.as_str().to_string())
    }

    /// The list type a list-returning function lowers its return
    /// expression against: the element type and size of its
    /// out-struct's vals field.
    pub(crate) fn list_ret_want(&self, info: &FnInfo) -> Option<Ty> {
        if info.out_scheme.as_deref() != Some("list") {
            return None;
        }
        let out_name = info.out_struct.as_ref()?;
        let fields = self.struct_fields(out_name).ok()?;
        match &fields[0].1 {
            Ty::List(e, n) => Some(Ty::List(e.clone(), *n)),
            _ => None,
        }
    }

    pub(crate) fn build_return_struct(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<String, Refusal> {
        let scheme = info.out_scheme.clone().unwrap_or_default();
        let items = match node {
            Node::Tuple(items) => items,
            _ => unreachable!(),
        };
        if scheme == "res" {
            let first = &items[0];
            if !matches!(first, Node::Atom(_)) {
                return Err(Refusal::new(
                    "4012",
                    "Res result must start with ok/error".to_string(),
                ));
            }
            let first_name = match first {
                Node::Atom(a) => a.clone(),
                _ => unreachable!(),
            };
            if first_name == "ok" {
                let mut vv = self.lower_expr(&items[1], env, w, atoms, None)?;
                vv = self.coerce(&vv, &Ty::I64)?;
                return Ok(format!("Res {{ ok: true, v: {}, err: 0 }}", vv.code.as_str()));
            }
            if first_name == "error" {
                let r = &items[1];
                if let Node::Atom(reason) = r {
                    let code = self.res_err_code(reason);
                    return Ok(format!(
                        "Res {{ ok: false, v: 0, err: {} }}",
                        code
                    ));
                }
                return Err(Refusal::new(
                    "4012",
                    "error reason must be an atom".to_string(),
                ));
            }
            return Err(Refusal::new("4012", "bad Res first atom".to_string()));
        }
        if scheme == "tagged" {
            let first = &items[0];
            if !matches!(first, Node::Atom(_)) {
                return Err(Refusal::new(
                    "4012",
                    "tagged result must start with an atom".to_string(),
                ));
            }
            let first_name = match first {
                Node::Atom(a) => a.clone(),
                _ => unreachable!(),
            };
            let code = info
                .atom_codes
                .iter()
                .find(|(n, _)| n == &first_name)
                .map(|(_, c)| *c)
                .unwrap_or(0);
            let mut vv = self.lower_expr(&items[1], env, w, atoms, None)?;
            vv = self.coerce(&vv, &Ty::I64)?;
            return Ok(format!(
                "{} {{ tag: {}, v: {} }}",
                info.out_struct.as_ref().unwrap(),
                code,
                vv.code.as_str()
            ));
        }
        if scheme == "plain" {
            let fields = self.struct_fields(info.out_struct.as_ref().unwrap())?;
            let mut parts: Vec<String> = Vec::new();
            for (i, (fname, ftype)) in fields.iter().enumerate() {
                let mut vv = self.lower_expr(&items[i], env, w, atoms, None)?;
                vv = self.coerce(&vv, ftype)?;
                parts.push(format!("{}: {}", fname, vv.code.as_str()));
            }
            return Ok(format!(
                "{} {{ {} }}",
                info.out_struct.as_ref().unwrap(),
                parts.join(", ")
            ));
        }
        Err(Refusal::new(
            "4012",
            "bad return struct scheme".to_string(),
        ))
    }
}
