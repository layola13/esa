//! G19 (Items 5-6): decide whether the emitted .sla needs the
//! `sla_std/bytes.sla` import.
//!
//! Two shapes emit bytes_* calls:
//! (a) a Bytes comparison emits bytes_eq (equality) or bytes_cmp
//!     (ordering, G21 Item 1) — the comparison operands may be
//!     variables holding dynamic binaries, so the scan is
//!     conjunctive: the module must contain both a binary source
//!     (a Bin node — literals and constructions are the only way
//!     a Bytes value enters a program that has no binctor/binmatch
//!     fn and no maps: call) and a comparison. Neither binary2
//!     nor expr_isbinary has ==, and no == positive has a Bin
//!     node, so no existing golden gains the import for this
//!     reason; the same holds for ordering (no Bin positive has
//!     an ordering comparison, verified per-case in PLAN-gate21).
//! (b) a function with a Bytes-typed parameter (or returning
//!     Bytes) may receive a binary literal, which the call
//!     lowering materializes with bytes_new/bytes_push (Item 5's
//!     guard_isbinary positive: f(x: Bytes)). No existing positive
//!     has a Bytes-typed parameter, so no existing golden gains
//!     the import for this reason either.
//!
//! G23 (Item 4): a ByteSlice comes from a Bin pattern, which lives in
//! a clause head (`f(<<A:8, Rest/binary>>) -> ...`), not in a body
//! statement — so the scan also walks clause args, or a module whose
//! only Bin node is a head pattern would lose the import and the
//! emitted bytes_* calls would fail to resolve.
use crate::node_children;
use esa_ast::{ FnInfo, FnKey, Module, Node, Ty };

/// True when the module needs the bytes import for either of the
/// shapes above.
pub(crate) fn module_needs_bytes_import(
    module: &Module,
    fns: &[(FnKey, FnInfo)],
) -> bool {
    if fns.iter().any(|(_, info)| {
        info.param_types.iter().any(|t| *t == Ty::Bytes)
            || info.ret_type == Some(Ty::Bytes)
            || !info.bl_mixed.is_empty()
    }) {
        return true;
    }
    let mut has_bin = false;
    let mut has_eq = false;
    for (_, clauses) in &module.funcs {
        for clause in clauses {
            for arg in &clause.args {
                scan(arg, &mut has_bin, &mut has_eq);
            }
            for stmt in &clause.body {
                scan(stmt, &mut has_bin, &mut has_eq);
            }
        }
    }
    has_bin && has_eq
}

fn scan(node: &Node, has_bin: &mut bool, has_eq: &mut bool) {
    if matches!(node, Node::Bin { .. }) {
        *has_bin = true;
    }
    if let Node::BinOp { op, .. } = node {
        if matches!(
            op.as_str(),
            "==" | "/=" | "=:=" | "=:= " | "=/=" | "<" | "=<" | ">" | ">="
        ) {
            *has_eq = true;
        }
    }
    for child in node_children(node) {
        scan(&child, has_bin, has_eq);
    }
}
