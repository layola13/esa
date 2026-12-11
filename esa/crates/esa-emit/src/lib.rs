//! esa-emit: the Translator (Erlang AST -> SLA text).
//! Mirrors Python Translator in translator/erl2sla.py.
use esa_ast::{ Code, Field, FnInfo, FnKey, Module, Node, Refusal, Ty };
use crate::link_params::LinkParam;
use esa_eval::eval::run_main_trace;
use esa_eval::eval::TraceEntry;
pub use esa_eval::eval::EVAL_STACK_SIZE;
use esa_eval::Evaluator;

pub mod actor;
pub mod actor_mb;
pub mod actor_mb_collect;
pub mod actor_mb_emit;
pub mod actor_mb_round;
pub mod actor_mb_msg;
pub mod actor_mb_recv;
pub mod actor_mb_spawn;
pub mod actor_mb_value;
pub mod argpush;
pub mod atom_ord;
pub mod atomcode;
pub mod bifs;
pub mod bifs_tuple_lists;
pub mod bllist;
pub mod binfn;
pub mod bind;
pub mod bytes_mat;
pub mod bytes_scan;
pub mod call;
pub mod call_fallback;
pub mod case;
pub mod case_value;
pub mod coerce;
pub mod cons;
mod display_tuple;
pub mod expr;
pub mod expr_call;
pub mod expr_binop;
pub mod fnlower;
pub mod forms;
pub mod fwd;
pub mod guard_str;
pub mod hetero_ord;
pub mod infer;
pub mod kind;
pub mod layout;
pub mod link_params;
pub mod list_eq;
pub mod list_exact;
pub mod list_hetero;
mod list_map_literal;
pub mod listlit;
pub mod listrec;
pub mod lists;
pub mod lit;
pub mod maintest;
pub mod mapfn;
pub mod maps;
pub mod maps_ops;
pub mod maps_rt;
pub mod nest_ord;
pub mod nest_pair;
pub mod nest_shape;
pub mod outlayout;
pub mod outlayout_shapes;
pub mod print;
pub mod print_render;
pub mod records;
pub mod retderive;
pub mod scalarpat;
pub mod slaparams;
pub mod slice_mat;
pub mod slice_tri;
pub mod stmt;
pub mod stmt_tri;
pub mod structfn;
pub mod testassert;
pub mod union;
pub mod writer;

pub use writer::Writer;

pub struct Translator {
    pub module: Module,
    pub src_name: String,
    pub ev: Evaluator,
    pub fns: Vec<(FnKey, FnInfo)>,
    /// Struct definitions in insertion order: (name, [(field, type)]).
    pub structs: Vec<(String, Vec<(String, Ty)>)>,
    pub diags: Vec<(String, String)>,
    pub panic_n: usize,
    pub res_err_codes: Vec<(String, i64)>,
    pub res_next_err: i64,
    pub trace: Vec<(FnKey, TraceEntry)>,
    pub in_fields: Vec<(FnKey, Vec<Field>)>,
    pub global_atoms: Vec<(String, i64)>,
    pub spawn_map: Vec<(String, (String, Vec<Node>))>,
    /// G13 (C9): every pid variable bound by a spawn/spawn_link
    /// in main/0, whatever the spawned fun's body shape (the
    /// spawn_map above only holds server-call spawns). Link/monitor
    /// target checks and the pid-print refusal use this set.
    pub spawn_pids: std::collections::HashSet<String>,
    pub tmp_n: usize,
    /// Functions referenced only via `fun name/arity` (no direct call
    /// sites, hence no trace): their bodies are inlined at the capture
    /// sites (G4 item 3), so they get no param inference and no
    /// standalone emission.
    pub funref_only: Vec<FnKey>,
    /// G25: out-struct names that carry a Dual return triple
    /// {is_float, i, f} (see derive_output_layout). A call result
    /// typed Struct(name) with name in this set is a Dual value in
    /// a struct carrier — the comparison reads its fields instead
    /// of treating it as an ordinary struct.
    pub dual_out_structs: Vec<String>,
    /// G46: out-struct names carrying a Tri return triple
    /// {is_int, i, f} (see derive_output_layout). Mirrors
    /// dual_out_structs (comparison: slice_tri; print:
    /// print_render). Never reuse a Dual KOut name (G44 #37707).
    pub tri_out_structs: Vec<String>,
    /// G42 (A2): out-struct names that carry a flat hetero-list
    /// return {vals: [i64; N], n}, with the per-position types. A
    /// call result typed Struct(name) with name in this set is a
    /// HeteroList value -- the caller rebuilds that type (see
    /// lower_local_call). Mirrors dual_out_structs.
    pub hetero_out_structs: Vec<(String, Vec<Ty>)>,
    /// G27 (B): depth of lowering positions where a statement-level
    /// guard must not be emitted because the value may never be
    /// evaluated at runtime (the right operand of andalso/orelse,
    /// lowered eagerly into the same statement block). While > 0,
    /// an unguarded Dual arithmetic refuses 4011 instead of
    /// emitting its float-form guard.
    pub guard_unsafe: usize,
    /// An exact dynamic float match may have to distinguish the two zeros.
    pub(crate) needs_float_match_math: bool,
    /// Sequencing context for ordinary calls that would otherwise
    /// remain as inline SLA expressions.
    pub(crate) eager_value_calls: bool,
    /// G44 (A): guard string-comparison helpers synthesized while
    /// lowering (one per var-vs-var guard site): the .sla text of
    /// each `__erlsa_guard_str_ord_N` helper fn, emitted into the
    /// body after the module functions (see print.rs lower()).
    /// `guard_str_helper_n` is the next helper number.
    pub guard_str_helpers: Vec<String>,
    pub guard_str_helper_n: usize,
    /// G5 mailbox state (actor semantic completion gate).
    /// mb_servers: actor servers lowered with the mailbox model
    /// (multi-clause receive, after, exit/1 in body, or link/monitor
    /// target). pid_codes: spawn pid var -> pid code (main is 0;
    /// spawn sites in main count 1, 2, ... in source order).
    /// mb_links / mb_mons / mb_trap: main's currently active links,
    /// monitors (ref var, target pid var, ref id) and trap flag,
    /// tracked linearly while lowering main/0 (reset per pass).
    /// mb_mon_next: next monitor ref id to assign (reset per pass).
    /// mb_in_main / mb_in_round: lowering context flags.
    /// mb_reply_vars: pid vars bound by the current receive pattern
    /// that a round body sends replies to (per clause body).
    /// mb_uses: the module uses any mailbox feature (emit helpers).
    /// mb_clients (G7 item B): non-main, non-mb-server functions
    /// that take the caller's mailbox as an extra `mb_caller:
    /// SimMailbox` parameter — the main-reachable functions that can
    /// reach a receive-as-value (directly or through another
    /// mb-client), so a receive-as-value can live in a client
    /// function. mb_caller_var: the mailbox variable in scope while
    /// lowering main/0 ("mb_main") or an mb-client body ("mb_caller"),
    /// None elsewhere; lower_local_call appends it when the callee
    /// is an mb-client.
    pub mb_servers: std::collections::HashSet<FnKey>,
    pub mb_clients: std::collections::HashSet<FnKey>,
    pub mb_caller_var: Option<String>,
    pub pid_codes: Vec<(String, i64)>,
    pub mb_links: Vec<String>,
    pub mb_mons: Vec<(String, String, i64)>,
    pub mb_trap: bool,
    pub mb_mon_next: i64,
    pub mb_in_main: bool,
    pub mb_in_round: bool,
    pub mb_reply_vars: std::collections::HashSet<String>,
    pub mb_uses: bool,
    /// G14 (C1): receive-clause bindings that leak out of a
    /// statement-form receive in main/0. `recv_leak_names` is the
    /// set of bound variable names used by later main statements
    /// (computed by lower_main before lowering each receive);
    /// `recv_leak_holders` maps each such name to its holder temp,
    /// assigned inside the matched clause and read after the
    /// receive. Both are empty unless a receive actually leaks.
    pub recv_leak_names: std::collections::HashSet<String>,
    pub recv_leak_holders: std::collections::HashMap<String, String>,
    /// G14 (C2): link-family parameters of non-main functions
    /// (keyed by function; see LinkParam). Computed in infer()
    /// from the module AST; filled with monitor ids in collect_mb.
    pub link_params: std::collections::HashMap<FnKey, Vec<LinkParam>>,
    /// G14 (C2): first monitor ref id main/0 may use — one past
    /// the ids pre-assigned to link-helper monitors, so helper and
    /// main monitors never collide. Reset by reset_mb_main_state.
    pub mb_mon_base: i64,
    /// G14 (C2): the function currently being lowered (its body);
    /// Some(("main", 0)) while lowering main/0 or its @test replay.
    /// lower_link_family uses it to find a helper's table entry.
    pub cur_fn: Option<FnKey>,
}

impl Translator {
    pub fn new(module: Module, src_name: String) -> Result<Translator, Refusal> {
        let ev = Evaluator::new(module.clone());
        let mut tr = Translator {
            module,
            src_name,
            ev,
            fns: Vec::new(),
            structs: Vec::new(),
            diags: Vec::new(),
            panic_n: 500,
            res_err_codes: Vec::new(),
            res_next_err: 1,
            trace: Vec::new(),
            in_fields: Vec::new(),
            global_atoms: Vec::new(),
            spawn_map: Vec::new(),
            spawn_pids: std::collections::HashSet::new(),
            tmp_n: 0,
            funref_only: Vec::new(),
            dual_out_structs: Vec::new(),
            tri_out_structs: Vec::new(),
            hetero_out_structs: Vec::new(),
            guard_unsafe: 0,
            needs_float_match_math: false,
            eager_value_calls: false,
            guard_str_helpers: Vec::new(),
            guard_str_helper_n: 0,
            mb_servers: std::collections::HashSet::new(),
            mb_clients: std::collections::HashSet::new(),
            mb_caller_var: None,
            pid_codes: Vec::new(),
            mb_links: Vec::new(),
            mb_mons: Vec::new(),
            mb_trap: false,
            mb_mon_next: 1,
            mb_in_main: false,
            mb_in_round: false,
            mb_reply_vars: std::collections::HashSet::new(),
            mb_uses: false,
            recv_leak_names: std::collections::HashSet::new(),
            recv_leak_holders: std::collections::HashMap::new(),
            link_params: std::collections::HashMap::new(),
            mb_mon_base: 1,
            cur_fn: None,
        };
        tr.infer()?;
        Ok(tr)
    }

    pub fn fn_info(&self, key: &FnKey) -> &FnInfo {
        self.fns
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, i)| i)
            .unwrap()
    }

    pub fn fn_info_mut(&mut self, key: &FnKey) -> &mut FnInfo {
        self.fns
            .iter_mut()
            .find(|(k, _)| k == key)
            .map(|(_, i)| i)
            .unwrap()
    }

    pub fn has_fn(&self, key: &FnKey) -> bool {
        self.fns.iter().any(|(k, _)| k == key)
    }

    pub fn struct_fields(&self, name: &str) -> Result<Vec<(String, Ty)>, Refusal> {
        self.structs
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, f)| f.clone())
            .ok_or_else(|| Refusal::new("4012", format!("unknown struct {}", name)))
    }

    pub fn trace_get(&self, key: &FnKey) -> Option<&TraceEntry> {
        self.trace
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, e)| e)
    }

    // ---------- helpers ----------
    pub fn panic(&mut self) -> usize {
        let n = self.panic_n;
        self.panic_n += 1;
        n
    }

    pub fn add_struct(
        &mut self,
        name: &str,
        fields: Vec<(String, Ty)>,
    ) -> Result<String, Refusal> {
        if let Ok(existing) = self.struct_fields(name) {
            if existing != fields {
                return Err(Refusal::new(
                    "4012",
                    format!("struct {} redefined differently", name),
                ));
            }
            return Ok(name.to_string());
        }
        self.structs.push((name.to_string(), fields));
        Ok(name.to_string())
    }

    pub fn res_err_code(&mut self, reason: &str) -> i64 {
        if let Some((_, c)) = self.res_err_codes.iter().find(|(r, _)| r == reason) {
            return *c;
        }
        let c = self.res_next_err;
        self.res_next_err += 1;
        self.res_err_codes.push((reason.to_string(), c));
        c
    }

    // ---------- type inference ----------
    pub fn infer(&mut self) -> Result<(), Refusal> {
        // G14 (C2): link-family parameters first — infer_fn_types
        // needs the table to type pid parameters I64.
        self.collect_link_params()?;
        self.fns = self
            .module
            .funcs
            .iter()
            .map(|(k, _)| (k.clone(), FnInfo::new(k.clone())))
            .collect();
        // first pass: kinds from clause patterns
        let keys: Vec<FnKey> = self.module.funcs.iter().map(|(k, _)| k.clone()).collect();
        for key in &keys {
            let clauses = self.module.get_func(key).unwrap().clone();
            let kind = self.detect_kind(key, &clauses);
            self.fn_info_mut(key).kind = kind;
        }
        // second pass: param types via worklist over call sites
        self.infer_params()?;
        // G53 (D1): forwarding-aware widening (fwd.rs) — a parameter
        // forwarded only to a Tri callee widens to Tri; monotone, reruns cleanly.
        self.widen_fwd_types()?;
        Ok(())
    }

    fn infer_params(&mut self) -> Result<(), Refusal> {
        // Trace-driven typing: run main/0 with the evaluator and record
        // the runtime types of every call. Keep whatever was traced
        // before a failure (the trace lives on the evaluator object).
        let main_key: FnKey = ("main".to_string(), 0);
        if let Some(clauses) = self.module.get_func(&main_key).cloned() {
            // G11 Item 4: the trace evaluation runs on a dedicated
            // 1 GiB-stack thread (run_main_trace), so deep-recursion
            // programs complete their trace instead of stopping at
            // the old 200-level cap with a partial trace.
            self.trace = run_main_trace(self.module.clone(), &clauses[0].body);
        }
        // G4 item 3: functions referenced only via `fun name/arity`
        // have no direct call sites, hence no trace entry. Mark them
        // so infer_fn_types skips them and lower() does not emit them
        // standalone; their bodies are inlined at the capture sites.
        // (A function that is BOTH directly called and captured keeps
        // its trace and is inferred/emitted normally.)
        let mut funrefs: Vec<FnKey> = Vec::new();
        for (_, clauses) in &self.module.funcs {
            for cl in clauses {
                for arg in &cl.args {
                    collect_funrefs(arg, &mut funrefs);
                }
                for stmt in &cl.body {
                    collect_funrefs(stmt, &mut funrefs);
                }
            }
        }
        for key in funrefs {
            if self.trace_get(&key).is_none() && self.has_fn(&key) {
                if !self.funref_only.contains(&key) {
                    self.funref_only.push(key);
                }
            }
        }
        let keys: Vec<FnKey> = self.fns.iter().map(|(k, _)| k.clone()).collect();
        for key in &keys {
            if key.0 == "main" {
                continue;
            }
            self.infer_fn_types(key)?;
        }
        Ok(())
    }

    pub fn out_struct_name(&self, key: &FnKey) -> String {
        let mut s: String = key
            .0
            .split('_')
            .map(|w| {
                let mut c = w.chars();
                match c.next() {
                    Some(f) => f.to_ascii_uppercase().to_string() + c.as_str(),
                    None => String::new(),
                }
            })
            .collect();
        s.push_str("Out");
        s
    }

    pub fn in_struct_name(&self, key: &FnKey) -> String {
        let mut s: String = key
            .0
            .split('_')
            .map(|w| {
                let mut c = w.chars();
                match c.next() {
                    Some(f) => f.to_ascii_uppercase().to_string() + c.as_str(),
                    None => String::new(),
                }
            })
            .collect();
        s.push_str("In");
        s
    }
}

/// Immediate child nodes of a node (for generic tree walks). Mirrors
/// Python's `for v in node.values()` recursion over dicts/lists.
pub fn node_children(node: &Node) -> Vec<Node> {
    match node {
        Node::Tuple(items) => items.clone(),
        Node::List { items, tail } => {
            let mut v = items.clone();
            if let Some(t) = tail {
                v.push((**t).clone());
            }
            v
        }
        Node::Bin { segs } => segs.clone(),
        Node::BinSeg { e, .. } => vec![(**e).clone()],
        Node::Call { args, .. } => args.clone(),
        Node::BinOp { l, r, .. } => vec![(**l).clone(), (**r).clone()],
        Node::UnOp { e, .. } => vec![(**e).clone()],
        Node::Case { expr, clauses } => {
            let mut v = vec![(**expr).clone()];
            for cl in clauses {
                v.push(cl.pat.clone());
                if let Some(g) = &cl.guard {
                    v.extend(g.clone());
                }
                v.extend(cl.body.clone());
            }
            v
        }
        Node::Match { pat, expr } => vec![(**pat).clone(), (**expr).clone()],
        Node::Comp { expr, gens } => {
            let mut v = vec![(**expr).clone()];
            for (p, s) in gens {
                if let Some(p) = p {
                    v.push(p.clone());
                }
                v.push(s.clone());
            }
            v
        }
        Node::Fun { params, body } => {
            let mut v = params.clone();
            v.extend(body.clone());
            v
        }
        Node::Receive { clauses, after } => {
            let mut v = Vec::new();
            for cl in clauses {
                v.push(cl.pat.clone());
                if let Some(g) = &cl.guard {
                    v.extend(g.clone());
                }
                v.extend(cl.body.clone());
            }
            if let Some(a) = after {
                v.push(a.timeout.clone());
                v.extend(a.body.clone());
            }
            v
        }
        Node::Try {
            body,
            of_clauses,
            catch_body,
        } => {
            let mut v = body.clone();
            for cl in of_clauses {
                v.push(cl.pat.clone());
                if let Some(g) = &cl.guard {
                    v.extend(g.clone());
                }
                v.extend(cl.body.clone());
            }
            v.extend(catch_body.clone());
            v
        }
        Node::Send { to, msg } => vec![(**to).clone(), (**msg).clone()],
        Node::Begin { body } => body.clone(),
        _ => Vec::new(),
    }
}

/// Regex-equivalent helpers (mirrors the Python `re.match` checks):
/// `^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z0-9_]+)*$` (plain name/field path)
/// and the same with trailing `(\[\d+\])*$` (array indexing allowed).
pub fn is_simple_path(code: &str) -> bool {
    is_simple_code_parts(code, false)
}

pub fn is_simple_code(code: &str) -> bool {
    is_simple_code_parts(code, true)
}

fn is_simple_code_parts(code: &str, allow_index: bool) -> bool {
    let b = code.as_bytes();
    let ident_start = |c: u8| c.is_ascii_alphabetic() || c == b'_';
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    if b.is_empty() || !ident_start(b[0]) {
        return false;
    }
    let mut i = 1;
    while i < b.len() && ident(b[i]) {
        i += 1;
    }
    loop {
        if i < b.len() && b[i] == b'.' {
            i += 1;
            if i >= b.len() || !ident_start(b[i]) {
                return false;
            }
            while i < b.len() && ident(b[i]) {
                i += 1;
            }
        } else if allow_index && i < b.len() && b[i] == b'[' {
            i += 1;
            if i >= b.len() || !b[i].is_ascii_digit() {
                return false;
            }
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            if i >= b.len() || b[i] != b']' {
                return false;
            }
            i += 1;
        } else {
            break;
        }
    }
    i == b.len()
}

/// Collect every `fun name/arity` reference in a node tree (G4 item 3).
pub fn collect_funrefs(node: &Node, out: &mut Vec<FnKey>) {
    if let Node::FunRef { name, arity } = node {
        out.push((name.clone(), *arity as usize));
    }
    for child in node_children(node) {
        collect_funrefs(&child, out);
    }
}
