//! Function lowering (mirrors Python Translator._lower_fn and the
//! _lower_scalar_fn/_lower_struct_fn/_lower_listrec_fn/_lower_binctor_fn/
//! _lower_binmatch_fn/_lower_actor_*_fn family plus _lower_body/_lower_stmt/
//! _lower_return/_lower_guard/_lower_case_* helpers).
use crate::expr::VEnv;
use crate::{Translator, Writer};
use esa_ast::value::{ type_of_value, Env };
use esa_ast::{ Code, FnClause, FnInfo, FnKey, Node, Refusal, Ty, Val, Value };
use esa_ast::ty::sla_type;
use std::collections::{ HashMap };

const SLA_KEYWORDS: &[&str] = &[
    "type", "struct", "fn", "let", "if", "else", "while", "for", "return",
    "break", "continue", "import", "test", "true", "false", "panic", "match",
    "as", "in", "is", "and", "or", "not", "mod", "div", "rem", "mut", "pub",
    "use",
];


impl Translator {
    pub fn lower_fn(&mut self, key: &FnKey, out: &mut Writer) -> Result<(), Refusal> {
        let info = self.fn_info(key).clone();
        // G14 (C2): the function being lowered — lower_link_family
        // uses it to find a link-helper's table entry.
        self.cur_fn = Some(key.clone());
        // G7 item B: an mb-client body lowers with the caller's
        // mailbox in scope ("mb_caller"); any other function lowers
        // with no mailbox in scope (lower_local_call refuses a call
        // to an mb-client from such a function).
        self.mb_caller_var = if self.mb_clients.contains(key) {
            Some("mb_caller".to_string())
        } else {
            None
        };
        // EXPECTED.md: a binary pattern inside a case must be refused
        // as 4014. (Tuple/list case patterns are supported since G4 and
        // handled in case_clause; Python reports 4012 for the old
        // neg_pattern shape — its known limitation — while the Rust
        // port refuses binary patterns as 4014 here.)
        if let Some(clauses) = self.module.get_func(key) {
            for cl in clauses {
                for stmt in &cl.body {
                    Self::check_case_patterns(stmt)?;
                }
            }
        }
        match info.kind.as_str() {
            "scalar" => self.lower_scalar_fn(key, &info, out),
            "struct" => self.lower_struct_fn(key, &info, out),
            "listrec" => self.lower_listrec_fn(key, &info, out),
            "binctor" => self.lower_binctor_fn(key, &info, out),
            "binmatch" => self.lower_binmatch_fn(key, &info, out),
            "actor_server" => self.lower_actor_server_fn(key, &info, out),
            "actor_client" => self.lower_actor_client_fn(key, &info, out),
            _ => Err(Refusal::new(
                "4012",
                format!("unknown fn kind {}", info.kind),
            )),
        }
    }

    /// Recursively check every case expression in a statement tree for
    /// binary patterns (4014, mirroring `_case_clause`). Tuple and list
    /// patterns are NOT refused here since G4: `case_clause` supports
    /// them on struct/list scrutinees and refuses the shapes it cannot
    /// encode itself.
    pub(crate) fn check_case_patterns(node: &Node) -> Result<(), Refusal> {
        if let Node::Case { clauses, .. } = node {
            for cl in clauses {
                match &cl.pat {
                    Node::Bin { .. } => {
                        return Err(Refusal::new(
                            "4014",
                            "binary pattern in case not supported".to_string(),
                        ))
                    }
                    Node::Var(_) | Node::Atom(_) | Node::Int(_) | Node::Float(_)
                    | Node::Tuple(_) | Node::List { .. } => {}
                    _ => {
                        return Err(Refusal::new(
                            "4014",
                            "unsupported case pattern".to_string(),
                        ))
                    }
                }
            }
        }
        for child in crate::node_children(node) {
            Self::check_case_patterns(&child)?;
        }
        Ok(())
    }

    pub(crate) fn sla_name(&self, name: &str) -> String {
        if SLA_KEYWORDS.contains(&name) {
            format!("{}_", name)
        } else {
            name.to_string()
        }
    }

    pub(crate) fn sla_param_names(&self, key: &FnKey, _info: &FnInfo) -> Vec<String> {
        let clauses = self.module.get_func(key).unwrap();
        let mut names = Vec::new();
        for j in 0..clauses[0].args.len() {
            let mut nm: Option<String> = None;
            for cl in clauses {
                if let Node::Var(v) = &cl.args[j] {
                    if v != "_" {
                        nm = Some(v.to_lowercase());
                        break;
                    }
                }
            }
            names.push(match nm {
                Some(n) => self.sla_name(&n),
                None => format!("p{}", j),
            });
        }
        names
    }

    /// Length parameter name for a list parameter `nm` (D2, G8):
    /// the (arr, len) pair is declared `<nm>: [T; N], <nm>_len: i64`.
    pub(crate) fn list_len_name(nm: &str) -> String {
        format!("{}_len", nm)
    }

    /// Tag parameter name for a tagged-tuple parameter `nm` (D1, G8):
    /// the (tag, payload) pair is declared `<nm>_tag: i64, <nm>_v: T`.
    pub(crate) fn tuple_tag_name(nm: &str) -> String {
        format!("{}_tag", nm)
    }

    pub(crate) fn tuple_val_name(nm: &str) -> String {
        format!("{}_v", nm)
    }

    /// Int-slot name for a dual parameter `nm` (G9 L8): the
    /// (flag, int slot, float slot) triple is declared
    /// `is_<nm>: bool, <nm>_i: i64, <nm>_f: f64`.
    pub(crate) fn dual_int_name(nm: &str) -> String {
        format!("{}_i", nm)
    }

    /// Float-slot name for a dual parameter `nm` (G9 L8).
    pub(crate) fn dual_float_name(nm: &str) -> String {
        format!("{}_f", nm)
    }

    pub(crate) fn ret_want(&self, info: &FnInfo) -> Option<Ty> {
        if matches!(info.out_scheme.as_deref(), Some("tagged") | Some("plain")) {
            if let Some(s) = &info.out_struct {
                return Some(Ty::Struct(s.clone()));
            }
        }
        None
    }

    pub fn default_return_expr(&mut self, info: &FnInfo) -> String {
        let rt = info.ret_type.clone();
        // G25/G46: a Dual/Tri return's default is the zero
        // triple (the out-struct, not a scalar zero — ret_type
        // stays Dual/Tri so the struct name comes from
        // out_struct).
        if matches!(info.out_scheme.as_deref(), Some("dual") | Some("tri")) {
            if let Some(sname) = &info.out_struct {
                let fields = self.struct_fields(sname).unwrap_or_default();
                let inits: Vec<String> = fields
                    .iter()
                    .map(|(fname, ftype)| format!("{}: {}", fname, self.zero_expr(ftype)))
                    .collect();
                return format!("{} {{ {} }}", sname, inits.join(", "));
            }
        }
        if let Some(Ty::Struct(sname)) = &rt {
            let fields = self.struct_fields(sname).unwrap_or_default();
            let inits: Vec<String> = fields
                .iter()
                .map(|(fname, ftype)| format!("{}: {}", fname, self.zero_expr(ftype)))
                .collect();
            return format!("{} {{ {} }}", sname, inits.join(", "));
        }
        if let Some(Ty::Res) = rt {
            return "Res { ok: false, v: 0, err: 0 }".to_string();
        }
        if let Some(Ty::Bytes) = rt {
            return "bytes_new()".to_string();
        }
        if let Some(Ty::F64) = rt {
            return "0.0".to_string();
        }
        if let Some(Ty::Bool) = rt {
            return "false".to_string();
        }
        "0".to_string()
    }

    pub(crate) fn lower_scalar_fn(
        &mut self,
        key: &FnKey,
        info: &FnInfo,
        out: &mut Writer,
    ) -> Result<(), Refusal> {
        let clauses = self.module.get_func(key).unwrap().clone();
        let mut params = self.sla_params(key, info)?;
        let names = self.sla_param_names(key, info);
        // G7 item B: an mb-client takes the caller's mailbox as an
        // extra trailing parameter (mb_caller_var is set by lower_fn).
        if self.mb_clients.contains(key) {
            params.push(("mb_caller".to_string(), "SimMailbox".to_string()));
        }
        // G7 item B: an mb-client returns MbRet { v, mb } (the
        // received value plus the updated caller mailbox), not the
        // plain i64 the Erlang trace reports.
        let ret = if self.mb_clients.contains(key) {
            "MbRet".to_string()
        } else if matches!(info.out_scheme.as_deref(), Some("dual") | Some("tri")) {
            // G25/G46: a Dual/Tri return travels as the out-struct
            // triple; sla_type cannot render Ty::Dual/Ty::Tri.
            info.out_struct.clone().unwrap_or_else(|| "i64".to_string())
        } else {
            match &info.ret_type {
                Some(t) => sla_type(t)?,
                None => "i64".to_string(),
            }
        };
        let sig = params
            .iter()
            .map(|(n, t)| format!("{}: {}", n, t))
            .collect::<Vec<_>>()
            .join(", ");
        out.open(&format!("fn {}({}) -> {}", key.0, sig, ret));
        for (ci, cl) in clauses.iter().enumerate() {
            let (mut env, dual, tails) = self.scalar_clause_env(key, info, cl, &names)?;
            let conds = self.scalar_clause_conds(key, info, cl, &mut env, &dual, &names)?;
            let is_last = ci == clauses.len() - 1;
            if conds.is_empty() && is_last {
                self.emit_tail_copies(&tails, &mut env, out);
                self.lower_body(&cl.body, &mut env.clone(), out, info, &dual)?;
            } else {
                out.open(&format!(
                    "if {}",
                    if conds.is_empty() {
                        "true".to_string()
                    } else {
                        conds.join(" && ")
                    }
                ));
                self.emit_tail_copies(&tails, &mut env, out);
                self.lower_body(&cl.body, &mut env.clone(), out, info, &dual)?;
                out.close();
            }
        }
        if !self.clause_is_catchall(&clauses[clauses.len() - 1]) {
            let p = self.panic();
            out.w(&format!("panic({});", p));
            let d = self.default_return_expr(info);
            // G7 item B: the catch-all fallback is a function return,
            // so an mb-client wraps it in MbRet.
            let d = self.mb_ret_wrap(info, &d);
            out.w(&format!("return {};", d));
        }
        out.close_nosemi();
        out.w("");
        Ok(())
    }

    pub(crate) fn input_atom_code_pub(&self, info: &FnInfo, atom_name: &str) -> i64 {
        info.input_atom_code(atom_name)
    }

    pub(crate) fn clause_is_catchall(&self, cl: &FnClause) -> bool {
        if cl.guard.is_some() {
            return false;
        }
        cl.args.iter().all(|p| matches!(p, Node::Var(_)))
    }

    pub fn lower_guard(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        dual: &HashMap<String, String>,
    ) -> Result<String, Refusal> {
        if let Node::Call { module, name, args } = node {
            // G16 (K9): is_number joins is_integer/is_float on the
            // dual-aware path. A dual param is always a number, so
            // is_number reads "true" there (is_integer reads the
            // flag, is_float its negation); a monomorphic param is
            // decided from its env type (I64 or F64). An unknown
            // variable is refused 4011, exactly like is_integer.
            if module.is_none()
                && (name == "is_integer" || name == "is_float" || name == "is_number")
            {
                if let Node::Var(a) = &args[0] {
                    if let Some(d) = dual.get(a) {
                        // The dual flag `is_<param>` means "the value is
                        // an integer": is_integer reads it directly,
                        // is_float reads its negation. (G4: describe/1
                        // has is_float as its first clause and
                        // is_integer as its second; without the negation
                        // both lowered to `if is_x` and the float clause
                        // was unreachable, so @test panicked 107.)
                        // G24: a kind-B flag `isfa_<param>` means "the
                        // value is a float": is_float / is_number read
                        // it directly, is_integer is false.
                        if d.starts_with("isfa_") {
                            return Ok(if name == "is_integer" {
                                "false".to_string()
                            } else {
                                d.clone()
                            });
                        }
                        // G25: a kind-T flag `istr_<param>` means "the
                        // value is an integer" and the i64 slot holds
                        // the atom code when the value is an atom
                        // (atom codes start at 1, never 0 — layout.rs
                        // pattern_atoms). So is_float is "not int and
                        // the slot is 0", is_atom is "not int and the
                        // slot is nonzero", is_number is "int, or the
                        // slot is 0 (float)".
                        if d.starts_with("istr_") {
                            let nm = d.strip_prefix("istr_").unwrap();
                            let i = Self::dual_int_name(nm);
                            return Ok(match name.as_str() {
                                "is_integer" => d.clone(),
                                "is_float" => {
                                    format!("(!{} && {} == 0)", d, i)
                                }
                                _ => format!("({} || {} == 0)", d, i),
                            });
                        }
                        // G25: a kind-BL flag `isbin_<param>` means
                        // "the value is a binary": it is never a
                        // number, so all three numeric predicates
                        // are false here.
                        if d.starts_with("isbin_") {
                            return Ok("false".to_string());
                        }
                        if name == "is_integer" {
                            return Ok(d.clone());
                        }
                        if name == "is_float" {
                            return Ok(format!("(!{})", d));
                        }
                        return Ok("true".to_string());
                    }
                    if let Some(v) = env.get(a) {
                        // G24: a pure-trace Dual var is dummy-bound
                        // to its flag code ("isfa_<param>", "is
                        // float"): is_float / is_number read the
                        // flag, is_integer is false.
                        if v.ty == Ty::Dual {
                            return Ok(if name == "is_integer" {
                                "false".to_string()
                            } else {
                                v.code.as_str().to_string()
                            });
                        }
                        // G53 (D2): a Union var reads numeric
                        // predicates off the flag (see union.rs).
                        if let Ty::Union(..) = &v.ty {
                            return self.union_num_pred(name, &v);
                        }
                        if name == "is_integer" {
                            return Ok(if v.ty == Ty::I64 {
                                "true".to_string()
                            } else {
                                "false".to_string()
                            });
                        }
                        if name == "is_float" {
                            return Ok(if v.ty == Ty::F64 {
                                "true".to_string()
                            } else {
                                "false".to_string()
                            });
                        }
                        return Ok(if matches!(v.ty, Ty::I64 | Ty::F64) {
                            "true".to_string()
                        } else {
                            "false".to_string()
                        });
                    }
                    return Err(Refusal::new(
                        "4011",
                        "type test on unknown var".to_string(),
                    ));
                }
                return Err(Refusal::new(
                    "4011",
                    "type test on unknown var".to_string(),
                ));
            }
            if module.is_none()
                && matches!(
                    name.as_str(),
                    "is_list" | "is_tuple" | "is_atom" | "is_function" | "is_map" | "is_binary"
                )
            {
                return self.guard_type_pred(name, &args[0], env, dual);
            }
            if module.is_none() {
                return Err(Refusal::new(
                    "4003",
                    format!("guard call {} not supported", name),
                ));
            }
        }
        if let Node::BinOp { op, l, r } = node {
            if op == "and" || op == "andalso" {
                let ls = self.lower_guard(l, env, dual)?;
                let rs = self.lower_guard(r, env, dual)?;
                return Ok(format!("({} && {})", ls, rs));
            }
            if op == "or" || op == "orelse" {
                let ls = self.lower_guard(l, env, dual)?;
                let rs = self.lower_guard(r, env, dual)?;
                return Ok(format!("({} || {})", ls, rs));
            }
            let mut w2 = Writer::new();
            let mut l = self.lower_expr(l, env, &mut w2, None, None)?;
            // G11: an operand that emits statements (a runtime cons,
            // a list-returning call, lists:sum, ...) cannot live in
            // a guard — this scratch writer is discarded, so the
            // statements would vanish and the value would dangle.
            // Refuse loudly instead of emitting broken SLA.
            if !w2.lines.is_empty() {
                return Err(Refusal::new(
                    "4012",
                    "statement-emitting expression in guard".to_string(),
                ));
            }
            let mut w3 = Writer::new();
            let mut r = self.lower_expr(r, env, &mut w3, None, None)?;
            if !w3.lines.is_empty() {
                return Err(Refusal::new(
                    "4012",
                    "statement-emitting expression in guard".to_string(),
                ));
            }
            // G41 A: a comparison against a static string literal
            // unrolls to a pure expression over the runtime char
            // list (see guard_str); G44: a var-vs-var comparison
            // calls a synthesized helper instead. Any other list
            // shape still refuses 4012 below.
            if let Some(s) = crate::guard_str::try_guard_str(op, &l, &r, self) {
                return Ok(s);
            }
            // G30: a list operand (a string is a char list) cannot be
            // compared in a guard -- the while-loop form needs
            // statements, and the scalar format below would panic on
            // as_str() (a Pair code is not a plain string; probes
            // p08/p14). Refuse loudly instead of panicking.
            if matches!(l.ty, Ty::List(..) | Ty::ByteSlice(..))
                || matches!(r.ty, Ty::List(..) | Ty::ByteSlice(..))
                || l.code.is_pair()
                || r.code.is_pair()
                || l.code.is_slice()
                || r.code.is_slice()
            {
                return Err(Refusal::new(
                    "4012",
                    "comparison on lists not supported in guard".to_string(),
                ));
            }
            if matches!(l.ty, Ty::I64 | Ty::F64) && matches!(r.ty, Ty::I64 | Ty::F64) {
                let t = if l.ty == Ty::F64 || r.ty == Ty::F64 {
                    Ty::F64
                } else {
                    Ty::I64
                };
                l = self.coerce(&l, &t)?;
                r = self.coerce(&r, &t)?;
            }
            let m = match op.as_str() {
                "==" => "==",
                "/=" => "!=",
                "=:= " => "==",
                "=:=" => "==",
                "=/=" => "!=",
                "=<" => "<=",
                "<" => "<",
                ">" => ">",
                ">=" => ">=",
                _ => {
                    return Err(Refusal::new(
                        "4003",
                        "unsupported guard expression".to_string(),
                    ));
                }
            };
            return Ok(format!(
                "({} {} {})",
                l.code.as_str(),
                m,
                r.code.as_str()
            ));
        }
        if let Node::UnOp { op, e } = node {
            if op == "not" {
                let s = self.lower_guard(e, env, dual)?;
                return Ok(format!("(!{})", s));
            }
        }
        Err(Refusal::new(
            "4003",
            "unsupported guard expression".to_string(),
        ))
    }

    /// G13 (C5): is_list/is_tuple/is_atom/is_function as guards. The
    /// predicate is decided statically from the argument's
    /// representation: a dual (int/float) parameter is never a
    /// list/tuple/atom/fun; a list is Ty::List or the G12 (vals, n)
    /// out-struct; a tuple is Ty::TupleVal, Ty::Res, or a struct whose
    /// fields are f0..fn; an atom is Ty::Atom; a fun is a Value::Fun
    /// static. A variable with no env entry is refused 4011 (same as
    /// is_integer). is_map (G13 K2) is a MapOut out-struct; a
    /// maps:from_list/put/update/remove call literal is a map too.
    /// G14 (C7): also used by lower_call for the predicates in
    /// expression position, hence pub(crate).
    pub(crate) fn guard_type_pred(
        &mut self,
        name: &str,
        arg: &Node,
        env: &VEnv,
        dual: &HashMap<String, String>,
    ) -> Result<String, Refusal> {
        let v: Option<Val> = match arg {
            Node::Var(a) => {
                // G24: a kind-B dual var (flag "isfa_<param>") is an
                // atom exactly when the flag is false; any other
                // dual var is never an atom (or a list/tuple/fun).
                // G25: a kind-T var (flag "istr_<param>") is an atom
                // exactly when the flag is false and the i64 slot
                // (the atom code, never 0) is nonzero; a kind-BL var
                // (flag "isbin_<param>") is a binary exactly when
                // the flag is true and a list exactly when false.
                if let Some(d) = dual.get(a) {
                    if d.starts_with("isfa_") && name == "is_atom" {
                        return Ok(format!("(!{})", d));
                    }
                    if d.starts_with("istr_") && name == "is_atom" {
                        let nm = d.strip_prefix("istr_").unwrap();
                        let i = Self::dual_int_name(nm);
                        return Ok(format!("(!{} && {} != 0)", d, i));
                    }
                    if d.starts_with("isbin_") {
                        if name == "is_binary" {
                            return Ok(d.clone());
                        }
                        if name == "is_list" {
                            return Ok(format!("(!{})", d));
                        }
                    }
                    return Ok("false".to_string());
                }
                env.get(a).cloned()
            }
            _ => match self.ev.ev(arg, &mut Env::new()) {
                Ok(sv) if name == "is_map" => {
                    return Ok(matches!(sv, Value::Map(_)).to_string());
                }
                // G15 (K9): a bare fun literal evaluates to
                // Value::Fun, which has no Ty (type_of_value
                // errors on it) — answer directly: only
                // is_function is true of a fun value.
                Ok(Value::Fun(..)) => {
                    return Ok(if name == "is_function" {
                        "true".to_string()
                    } else {
                        "false".to_string()
                    });
                }
                Ok(sv) => match type_of_value(&sv) {
                    Ok(t) => Some(Val::new(Code::Str(String::new()), t, Some(sv))),
                    Err(_) => None,
                },
                Err(_) => None,
            },
        };
        let Some(v) = v else {
            return Err(Refusal::new(
                "4011",
                "type test on unknown var".to_string(),
            ));
        };
        // G24: a pure-trace Dual var is dummy-bound to its flag
        // code; only is_atom reads the flag (negated), every other
        // predicate is false for it (the match below agrees).
        if v.ty == Ty::Dual && name == "is_atom" {
            return Ok(format!("(!{})", v.code.as_str()));
        }
        // G53 (D2): a Union var reads its container/scalar
        // predicates off the flag (see union.rs).
        if let Ty::Union(..) = &v.ty {
            return self.union_type_pred(name, &v);
        }
        let r = match name {
            "is_list" => !matches!(v.statik, Some(Value::Bytes(_)))
                && (matches!(v.ty, Ty::List(..))
                    || (!self.is_map_out_ty(&v.ty) && self.is_list_out_struct(&v.ty))),
            "is_tuple" => {
                matches!(v.ty, Ty::TupleVal(_) | Ty::Res) || self.is_tuple_struct(&v.ty)
            }
            "is_atom" => v.ty == Ty::Atom,
            "is_function" => matches!(v.statik, Some(Value::Fun(..))),
            // G15 (K9): numeric predicates in expression position
            // (guard position still routes is_integer/is_float
            // through lower_guard's own dual-aware paths, and
            // is_number stays refused 4003 there). A dual-slot
            // param is bound per-clause in env (I64 in an
            // is_integer clause, F64 in an is_float clause), so
            // the type test below reads the clause's own guard.
            "is_integer" => v.ty == Ty::I64,
            "is_float" => v.ty == Ty::F64,
            "is_number" => matches!(v.ty, Ty::I64 | Ty::F64),
            // G16 (K9): is_binary — a Bytes value (a binary
            // literal, or a variable typed Bytes) is a binary; a
            // char list is not (a string literal is a char list in
            // esa, so is_binary("a") is false). A dual param is
            // never a binary (the dual early-return above answers
            // "false" for it, like every other predicate).
            "is_binary" => {
                v.ty == Ty::Bytes || matches!(v.statik, Some(Value::Bytes(..)))
            }
            // MapOut is the native layout; the evaluator has a separate map tag.
            "is_map" => matches!(v.ty, Ty::Map(..)) || self.is_map_out_ty(&v.ty),
            _ => unreachable!(),
        };
        Ok(if r { "true".to_string() } else { "false".to_string() })
    }

    /// True when `t` is the G12 list out-struct (fields vals + n).
    fn is_list_out_struct(&self, t: &Ty) -> bool {
        if let Ty::Struct(sname) = t {
            if let Ok(fields) = self.struct_fields(sname) {
                return fields.len() >= 2
                    && fields[0].0 == "vals"
                    && matches!(&fields[0].1, Ty::List(..))
                    && fields[1].0 == "n"
                    && fields[1].1 == Ty::I64
                    && fields[2..].iter().all(|(n, _)| n.starts_with("lens"));
            }
        }
        false
    }

    /// True when `t` is a struct whose fields are exactly f0..fn
    /// (the plain-tuple out-struct shape).
    fn is_tuple_struct(&self, t: &Ty) -> bool {
        if let Ty::Struct(sname) = t {
            if let Ok(fields) = self.struct_fields(sname) {
                return !fields.is_empty()
                    && fields
                        .iter()
                        .enumerate()
                        .all(|(i, (n, _))| *n == format!("f{}", i));
            }
        }
        false
    }

    pub(crate) fn lower_body(
        &mut self,
        body: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        dual: &HashMap<String, String>,
    ) -> Result<(), Refusal> {
        for stmt in &body[..body.len() - 1] {
            self.lower_stmt(stmt, env, w, info, dual)?;
        }
        self.lower_return(&body[body.len() - 1], env, w, info, dual)
    }


}
