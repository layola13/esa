//! Scalar clause patterns (G11 Item 2) — split out of fnlower.rs (700-line file cap).
use crate::expr::VEnv;
use crate::{node_children, Translator, Writer};
use esa_ast::{Code, FnClause, FnInfo, FnKey, Node, Refusal, Ty, Val};
use esa_ast::ty::float_lit;
use std::collections::HashMap;

/// A list-pattern tail variable that must be materialised as a
/// shifted copy at the start of the clause body (G11 Item 2 fix):
/// the (arr, len-k) view shares the parameter array's base, so
/// element accesses through the view read the WRONG elements (the
/// head still sits at index 0 — measured 2026-12-01 18:26 CST:
/// member/2 recursed on the same head forever, count_the counted
/// all 90 words as `the`, bubble sorted wrong). The copy is emitted
/// after the clause guard check and the variable is rebound to the
/// fresh array; the view binding stays in place until then so
/// guards (which only read the length) still lower.
pub(crate) struct TailCopy {
    pub var: String,
    pub arr: String,
    pub len: String,
    pub k: usize,
    pub elem: Ty,
    pub cap: usize,
}

impl Translator {
    /// The type guard this clause pins on `var`, if any: scans the
    /// clause guard for `is_integer(var)` / `is_float(var)` (G9 L8)
    /// / `is_atom(var)` (G24). A clause with no type guard on the
    /// var returns None; the var is then left unbound in the clause
    /// env, so any use of it is refused 4011 ("unbound variable")
    /// by the ordinary lowering path instead of silently reading
    /// the wrong slot. (Moved here from fnlower.rs in G24 — that
    /// file was near the 700-line cap.)
    pub(crate) fn clause_dual_kind(cl: &FnClause, var: &str) -> Option<&'static str> {
        fn walk(node: &Node, var: &str) -> Option<&'static str> {
            if let Node::Call { module, name, args } = node {
                if module.is_none()
                    && (name == "is_integer" || name == "is_float" || name == "is_atom")
                {
                    if let Some(Node::Var(v)) = args.first() {
                        if v == var {
                            return Some(if name == "is_integer" {
                                "is_integer"
                            } else if name == "is_float" {
                                "is_float"
                            } else {
                                "is_atom"
                            });
                        }
                    }
                }
            }
            for child in node_children(node) {
                if let Some(k) = walk(&child, var) {
                    return Some(k);
                }
            }
            None
        }
        let guard = cl.guard.as_ref()?;
        for t in guard {
            if let Some(k) = walk(t, var) {
                return Some(k);
            }
        }
        None
    }

    /// Scan a guard for type predicates on a parameter and record
    /// the dual marks (G9; moved here from lib.rs in G24 — lib.rs
    /// was at the 700-line cap). is_integer/is_float accumulate in
    /// is_int_param as a '+'-joined guard set (first-seen order);
    /// is_atom is recorded separately in is_fa_param. A param is
    /// kind B (float/atom) iff its guard set is exactly
    /// {"is_float"} and it is in is_fa_param (see dual_kind).
    /// G25: is_number is recorded separately in is_number_param
    /// (it is not a dual mark — the param is Tri only when the
    /// trace also says Dual, see is_tri); is_binary is recorded
    /// separately in is_bin_param (kind BL).
    pub(crate) fn guard_dual(&mut self, node: &Node, args: &[Node], key: &FnKey) {
        if let Node::Call { module, name, args: cargs } = node {
            if module.is_none()
                && (name == "is_integer"
                    || name == "is_float"
                    || name == "is_atom"
                    || name == "is_number"
                    || name == "is_binary")
            {
                if let Node::Var(v) = &cargs[0] {
                    for (j, p) in args.iter().enumerate() {
                        if let Node::Var(pv) = p {
                            if pv == v {
                                let info = self.fn_info_mut(key);
                                if name == "is_atom" {
                                    if !info.is_fa_param.contains(&j) {
                                        info.is_fa_param.push(j);
                                    }
                                } else if name == "is_number" {
                                    if !info.is_number_param.contains(&j) {
                                        info.is_number_param.push(j);
                                    }
                                } else if name == "is_binary" {
                                    if !info.is_bin_param.contains(&j) {
                                        info.is_bin_param.push(j);
                                    }
                                } else if let Some(slot) = info
                                    .is_int_param
                                    .iter_mut()
                                    .find(|(k, _)| *k == j)
                                {
                                    if !slot.1.split('+').any(|g| g == name) {
                                        slot.1.push('+');
                                        slot.1.push_str(name);
                                    }
                                } else {
                                    info.is_int_param.push((j, name.clone()));
                                }
                            }
                        }
                    }
                }
            }
        }
        for child in node_children(node) {
            self.guard_dual(&child, args, key);
        }
    }

    /// True iff this clause guards `var` with is_binary(var)
    /// (G25, kind BL): walks the guard for an is_binary call on
    /// the variable. Mirrors clause_dual_kind's walk.
    pub(crate) fn clause_is_binary(cl: &FnClause, var: &str) -> bool {
        fn walk(node: &Node, var: &str) -> bool {
            if let Node::Call { module, name, args } = node {
                if module.is_none() && name == "is_binary" {
                    if let Some(Node::Var(v)) = args.first() {
                        if v == var {
                            return true;
                        }
                    }
                }
            }
            for child in node_children(node) {
                if walk(&child, var) {
                    return true;
                }
            }
            false
        }
        let Some(guard) = cl.guard.as_ref() else {
            return false;
        };
        guard.iter().any(|t| walk(t, var))
    }

    pub(crate) fn scalar_clause_env(
        &self,
        _key: &FnKey,
        info: &FnInfo,
        cl: &FnClause,
        names: &[String],
    ) -> Result<(VEnv, HashMap<String, String>, Vec<TailCopy>), Refusal> {
        let mut env: VEnv = HashMap::new();
        let mut dual: HashMap<String, String> = HashMap::new();
        let mut tails: Vec<TailCopy> = Vec::new();
        for (j, p) in cl.args.iter().enumerate() {
            let nm = &names[j];
            // G25: a Tri param (three-form, or is_number + trace
            // Dual) takes the same triple as a Dual param; its
            // flag is istr_<nm> ("is int"). Checked before
            // dual_kind: dual_kind answers "A" for an
            // is_number-only param and None for a three-form one.
            // A param marked both Tri and BL takes the Tri branch
            // here; binary/list call sites then refuse loudly.
            let tri = info.is_tri(j);
            if tri || info.dual_kind(j).is_some() {
                let kind = info.dual_kind(j);
                let var_name = match p {
                    Node::Var(v) => v.clone(),
                    _ => nm.clone(),
                };
                // G24: kind B names its flag isfa_<nm> ("is
                // float"); the flag name carries the kind (see
                // lower_guard / guard_type_pred). G25: kind T
                // names its flag istr_<nm> ("is int").
                let flag = if tri {
                    format!("istr_{}", nm)
                } else if kind == Some("B") {
                    format!("isfa_{}", nm)
                } else {
                    format!("is_{}", nm)
                };
                dual.insert(var_name, flag.clone());
                if let Node::Var(v) = p {
                    if v != "_" {
                        // G9 (L8): the value slot is chosen by THIS
                        // clause's own type guard, not by the last
                        // guard in the function (the old code read
                        // the global last guard, so a float clause
                        // read the i64 slot). A clause with no type
                        // guard on the var leaves it unbound here;
                        // any use is then refused 4011 as unbound.
                        // G24: a kind-B atom clause binds the i64
                        // slot as an Atom (it holds the atom code).
                        match Self::clause_dual_kind(cl, v) {
                            Some("is_integer") => {
                                env.insert(
                                    v.clone(),
                                    Val::new(
                                        Code::Str(Self::dual_int_name(nm)),
                                        Ty::I64,
                                        None,
                                    ),
                                );
                            }
                            Some("is_float") => {
                                env.insert(
                                    v.clone(),
                                    Val::new(
                                        Code::Str(Self::dual_float_name(nm)),
                                        Ty::F64,
                                        None,
                                    ),
                                );
                            }
                            Some("is_atom") => {
                                env.insert(
                                    v.clone(),
                                    Val::new(
                                        Code::Str(Self::dual_int_name(nm)),
                                        Ty::Atom,
                                        None,
                                    ),
                                );
                            }
                            _ => {
                                // G44: a pure-trace Tri parameter
                                // (no type guard on this clause)
                                // dummy-binds to its istr_ flag with
                                // type Tri, so it can be forwarded to
                                // a Tri parameter (argpush Tri->Tri
                                // arm). Any other unguarded dual
                                // keeps the unbound behaviour here.
                                if info.param_types.get(j) == Some(&Ty::Tri) {
                                    env.insert(
                                        v.clone(),
                                        Val::new(
                                            Code::Str(flag.clone()),
                                            Ty::Tri,
                                            None,
                                        ),
                                    );
                                }
                            }
                        }
                    }
                }
                continue;
            }
            // G25: kind BL (binary/list union) travels as four
            // slots (flag isbin_<nm> "is binary", Bytes slot
            // <nm>_b, list array <nm>, list len <nm>_len). An
            // is_binary clause binds the Bytes slot; any other
            // clause binds the list pair (the value is not a
            // binary there, so — call sites refuse non-Bytes /
            // non-List args — it is the list form).
            if info.is_bl(j) {
                let var_name = match p {
                    Node::Var(v) => v.clone(),
                    _ => nm.clone(),
                };
                dual.insert(var_name, format!("isbin_{}", nm));
                if let Node::Var(v) = p {
                    if v != "_" {
                        if Self::clause_is_binary(cl, v) {
                            env.insert(
                                v.clone(),
                                Val::new(
                                    Code::Str(format!("{}_b", nm)),
                                    Ty::Bytes,
                                    None,
                                ),
                            );
                        } else {
                            let lt = info.bl_list_ty(j).unwrap_or(Ty::List(
                                Box::new(Ty::I64),
                                1,
                            ));
                            env.insert(
                                v.clone(),
                                Val::new(
                                    Code::Pair(
                                        nm.clone(),
                                        Self::list_len_name(nm),
                                    ),
                                    lt,
                                    None,
                                ),
                            );
                        }
                    }
                }
                continue;
            }
            // G24: a pure-trace Dual param (no guard marks, the
            // trace saw float and atom) has no clause guard to
            // discriminate it, so it is dummy-bound to its flag code
            // with type Dual. Only type-only uses reach a value: a
            // Bytes comparison folds on the type (the flag code is
            // discarded); every value-needing use refuses loudly
            // (arithmetic via coerce 4011, non-Bytes comparison
            // 4012, print 4013, return via coerce 4011).
            if info.param_types.get(j) == Some(&Ty::Dual) {
                if let Node::Var(v) = p {
                    if v != "_" {
                        env.insert(
                            v.clone(),
                            Val::new(
                                Code::Str(format!("isfa_{}", nm)),
                                Ty::Dual,
                                None,
                            ),
                        );
                    }
                }
                continue;
            }
            let t = info
                .param_types
                .get(j)
                .cloned()
                .unwrap_or(Ty::I64);
            // G11 Item 2: a list-pattern argument destructures the
            // (arr, len) pair the parameter travels as (G8 D2):
            // heads bind array slots, a named tail binds a
            // (arr, len - k) view of the same array (no copy).
            // Literal heads bind nothing here; their checks live in
            // scalar_clause_conds. A nested head pattern is refused
            // 4014 (no array representation for it).
            if let Node::List { items, tail } = p {
                let et = match &t {
                    Ty::List(e, _) => (**e).clone(),
                    _ => {
                        return Err(Refusal::new(
                            "4011",
                            "list pattern on non-list parameter".to_string(),
                        ))
                    }
                };
                for (j2, item) in items.iter().enumerate() {
                    match item {
                        Node::Var(v) => {
                            if v != "_" {
                                env.insert(
                                    v.clone(),
                                    Val::new(
                                        Code::Str(format!("{}[{}]", nm, j2)),
                                        et.clone(),
                                        None,
                                    ),
                                );
                            }
                        }
                        Node::Int(_) | Node::Float(_) | Node::Atom(_) => {}
                        _ => {
                            return Err(Refusal::new(
                                "4014",
                                "unsupported scalar list pattern head".to_string(),
                            ))
                        }
                    }
                }
                if let Some(tail_node) = tail {
                    match &**tail_node {
                        Node::Var(v) => {
                            if v != "_" {
                                let len_code = format!(
                                    "({} - {})",
                                    Self::list_len_name(nm),
                                    items.len()
                                );
                                env.insert(
                                    v.clone(),
                                    Val::new(
                                        Code::Pair(nm.clone(), len_code),
                                        t.clone(),
                                        None,
                                    ),
                                );
                                // G11 Item 2 fix: record the tail
                                // for materialisation (see TailCopy).
                                // The view binding above stays for
                                // guards; emit_tail_copies rebinds
                                // it to the shifted copy before the
                                // clause body runs.
                                if let Ty::List(e, cap) = &t {
                                    tails.push(TailCopy {
                                        var: v.clone(),
                                        arr: nm.clone(),
                                        len: Self::list_len_name(nm),
                                        k: items.len(),
                                        elem: (**e).clone(),
                                        cap: *cap,
                                    });
                                }
                            }
                        }
                        _ => {
                            return Err(Refusal::new(
                                "4014",
                                "unsupported scalar list pattern tail".to_string(),
                            ))
                        }
                    }
                }
                continue;
            }
            if let Node::Var(v) = p {
                if v != "_" {
                    // D2 (G8): a list parameter is bound as the
                    // (array, length) pair its two SLA parameters
                    // carry, so case-on-list / lists:sum / length see
                    // a proper list value.
                    // D1 (G8): a tagged-tuple parameter is bound as
                    // the (tag, payload) pair, so case-on-tuple sees
                    // a proper tagged value.
                    let val = match &t {
                        Ty::List(_, _) => {
                            let base = Val::new(
                                Code::Pair(nm.clone(), Self::list_len_name(nm)),
                                t.clone(),
                                None,
                            );
                            // G34: thread the shape of a list
                            // parameter (see nest_pair); a flat list
                            // carries List{Scalar, lens: None}, a
                            // nested list its `<nm>_lens` arrays.
                            if matches!(t, Ty::List(..)) {
                                base.with_shape(crate::nest_pair::param_shape(nm, &t))
                            } else {
                                base
                            }
                        }
                        Ty::TupleVal(ts)
                            if ts.len() == 2 && ts[0] == Ty::Atom =>
                        {
                            Val::new(
                                Code::Pair(
                                    Self::tuple_tag_name(nm),
                                    Self::tuple_val_name(nm),
                                ),
                                t.clone(),
                                None,
                            )
                        }
                        _ => Val::new(Code::Str(nm.clone()), t.clone(), None),
                    };
                    env.insert(v.clone(), val);
                }
            }
        }
        Ok((env, dual, tails))
    }

    /// Materialise list-pattern tail variables as shifted copies
    /// (G11 Item 2 fix, see TailCopy): allocate a fresh array of
    /// the parameter's capacity, copy elements k..len into it, and
    /// rebind the variable to (fresh array, len - k). Runs at the
    /// start of the clause body, after the guard check.
    pub(crate) fn emit_tail_copies(
        &mut self,
        tails: &[TailCopy],
        env: &mut VEnv,
        w: &mut Writer,
    ) {
        for t in tails {
            let tmp = self.tmp();
            let zero = self.zero_lit(&t.elem);
            w.w(&format!(
                "let {} = {};",
                tmp,
                crate::nest_pair::repeat_array(&zero, t.cap)
            ));
            let idx = self.tmp();
            w.w(&format!("let {} = 0;", idx));
            w.open(&format!("while {} < ({} - {})", idx, t.len, t.k));
            w.w(&format!(
                "{}[{}] = {}[({} + {})];",
                tmp, idx, t.arr, t.k, idx
            ));
            w.w(&format!("{} = {} + 1;", idx, idx));
            w.close_nosemi();
            env.insert(
                t.var.clone(),
                Val::new(
                    Code::Pair(tmp, format!("({} - {})", t.len, t.k)),
                    Ty::List(Box::new(t.elem.clone()), t.cap),
                    None,
                ),
            );
        }
    }

    pub(crate) fn scalar_clause_conds(
        &mut self,
        _key: &FnKey,
        info: &FnInfo,
        cl: &FnClause,
        env: &mut VEnv,
        dual: &HashMap<String, String>,
        names: &[String],
    ) -> Result<Vec<String>, Refusal> {
        let mut conds: Vec<String> = Vec::new();
        for (j, p) in cl.args.iter().enumerate() {
            let nm = &names[j];
            match p {
                Node::Var(_) => {}
                Node::Int(n) => conds.push(format!("{} == {}", nm, n)),
                Node::Float(f) => conds.push(format!("{} == {}", nm, float_lit(*f))),
                Node::Atom(a) => {
                    // G49 (C): a boolean pattern takes the GLOBAL
                    // code -- true/false never enter the input-atom
                    // table (layout.rs pattern_atoms excludes them),
                    // so the input code falls back to other_atom_code
                    // (1) for both; the call site encodes booleans
                    // with the global code (true=1, false=2).
                    let code = if a == "true" || a == "false" {
                        self.atom_code_global(a)
                    } else {
                        self.input_atom_code_pub(info, a)
                    };
                    conds.push(format!("{} == {}", nm, code));
                }
                // G11 Item 2: a list pattern checks the length and
                // any literal heads. `[]` checks length 0; `[..]`
                // checks exact length; `[.. | T]` checks length >=
                // k (the tail binding itself lives in
                // scalar_clause_env). A nested head pattern is
                // refused 4014.
                Node::List { items, tail } => {
                    let len_name = Self::list_len_name(nm);
                    match tail {
                        None => conds.push(format!("{} == {}", len_name, items.len())),
                        Some(t) => match &**t {
                            Node::Var(_) => conds.push(format!(
                                "{} >= {}",
                                len_name,
                                items.len()
                            )),
                            _ => {
                                return Err(Refusal::new(
                                    "4014",
                                    "unsupported scalar list pattern tail".to_string(),
                                ))
                            }
                        },
                    }
                    for (j2, item) in items.iter().enumerate() {
                        match item {
                            Node::Var(_) => {}
                            Node::Int(n) => {
                                conds.push(format!("{}[{}] == {}", nm, j2, n))
                            }
                            Node::Float(f) => conds.push(format!(
                                "{}[{}] == {}",
                                nm,
                                j2,
                                float_lit(*f)
                            )),
                            Node::Atom(a) => {
                                // G11 Item 2: a literal head compares
                                // against the GLOBAL atom code — the
                                // array elements it matches were
                                // lowered with global codes (see
                                // lower_expr), the only numbering
                                // shared across functions.
                                let code = self.atom_code_global(a);
                                conds.push(format!("{}[{}] == {}", nm, j2, code));
                            }
                            _ => {
                                return Err(Refusal::new(
                                    "4014",
                                    "unsupported scalar list pattern head".to_string(),
                                ))
                            }
                        }
                    }
                }
                _ => {
                    return Err(Refusal::new(
                        "4014",
                        "unsupported scalar pattern".to_string(),
                    ));
                }
            }
        }
        if let Some(guard) = &cl.guard {
            for t in guard {
                conds.push(self.lower_guard(t, env, dual)?);
            }
        }
        Ok(conds)
    }

}
