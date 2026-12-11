//! esa-check case list: the exam cases (name, source, golden,
//! generated dir, baseline kind) and the repo path. Split out of
//! main.rs (700-line file cap); the runner logic stays in main.rs.

pub const REPO: &str = "/media/vdb/xiaomao/esa-gen-fix-48588/erlsa";
pub const TRIAL: &str = "/media/vdb/beacon-erlang-trial";

/// Where a case's byte-compare baseline comes from (G4).
/// Python: the frozen translator's output (esa/py-baseline/<name>.sla).
/// Rust: reviewed Rust expected output (esa/expected-rust/<name>.sla),
/// for new-capability cases the frozen Python translator cannot
/// express (it refuses them or mistranslates them the same way the
/// old Rust code did). Independent verification still applies to both:
/// evaluator + @test + build-exe stdout byte-identical to the native
/// golden. Each Rust-baseline case records its divergence reason in
/// its exam README and in RESULT-gate4.md.
#[derive(Clone, Copy, PartialEq)]
pub enum Baseline {
    Python,
    Rust,
}

pub struct Case {
    pub name: &'static str,
    pub src: String,
    pub golden: String,
    pub gen_dir: String,
    pub baseline: Baseline,
}

pub fn cases() -> Vec<Case> {
    let mut v = vec![
        Case {
            name: "a_temp",
            src: format!("{}/a_temp.erl", TRIAL),
            golden: format!("{}/golden-a.txt", TRIAL),
            gen_dir: format!("{}/gen", TRIAL),
            // Rust (muse 48588): zero arrays now render in repeat
            // form ([0.0; 4]) instead of enumerated literals, so
            // the generated text diverges from the frozen Python
            // baseline by that spelling only (stdout still
            // byte-identical to the native golden).
            baseline: Baseline::Rust,
        },
        Case {
            name: "b_actor",
            src: format!("{}/b_actor.erl", TRIAL),
            golden: format!("{}/golden-b.txt", TRIAL),
            gen_dir: format!("{}/gen", TRIAL),
            baseline: Baseline::Python,
        },
        Case {
            name: "c_bits",
            src: format!("{}/c_bits.erl", TRIAL),
            golden: format!("{}/golden-c.txt", TRIAL),
            gen_dir: format!("{}/gen", TRIAL),
            baseline: Baseline::Python,
        },
        Case {
            name: "actor_msg",
            src: format!("{}/exam/actor_msg/actor_msg.esa", REPO),
            golden: format!("{}/exam/actor_msg/golden.txt", REPO),
            gen_dir: format!("{}/exam/actor_msg/gen", REPO),
            baseline: Baseline::Python,
        },
        Case {
            name: "actor_two",
            src: format!("{}/exam/actor_two/actor_two.esa", REPO),
            golden: format!("{}/exam/actor_two/golden.txt", REPO),
            gen_dir: format!("{}/exam/actor_two/gen", REPO),
            baseline: Baseline::Python,
        },
        Case {
            name: "binary2",
            src: format!("{}/exam/binary2/binary2.esa", REPO),
            golden: format!("{}/exam/binary2/golden.txt", REPO),
            gen_dir: format!("{}/exam/binary2/gen", REPO),
            baseline: Baseline::Python,
        },
        // G13: error_map moved from the Python baseline to a Rust
        // baseline. The frozen Python translator emits each case
        // clause as an independent `if`, so a statically-true guard
        // plus a catch-all both execute (it prints the catch-all's
        // output too). The G13 case fix chains clauses with
        // else-if/else, so only the first matching branch runs.
        // The Python baseline keeps the buggy emission; the Rust
        // expected output is the corrected one (stdout still
        // byte-identical to the native golden).
        Case {
            name: "error_map",
            src: format!("{}/exam/error_map/error_map.esa", REPO),
            golden: format!("{}/exam/error_map/golden.txt", REPO),
            gen_dir: format!("{}/exam/error_map/gen", REPO),
            baseline: Baseline::Rust,
        },
        Case {
            name: "exc_mixed",
            src: format!("{}/exam/exc_mixed/exc_mixed.esa", REPO),
            golden: format!("{}/exam/exc_mixed/golden.txt", REPO),
            gen_dir: format!("{}/exam/exc_mixed/gen", REPO),
            baseline: Baseline::Python,
        },
        Case {
            name: "guard",
            src: format!("{}/exam/guard/guard_case.esa", REPO),
            golden: format!("{}/exam/guard/golden.txt", REPO),
            gen_dir: format!("{}/exam/guard/gen", REPO),
            // Rust (G9 L8): the frozen Python translator emits the
            // old single-slot dual form; the Rust output uses the
            // (flag, int slot, float slot) triple. The Rust baseline
            // was reviewed byte-by-byte — the diff is the triple
            // only (signature, slot reads, call-site triples).
            baseline: Baseline::Rust,
        },
        Case {
            name: "list_ops",
            src: format!("{}/exam/list_ops/list_ops.esa", REPO),
            golden: format!("{}/exam/list_ops/golden.txt", REPO),
            gen_dir: format!("{}/exam/list_ops/gen", REPO),
            // Rust (muse 48588): zero arrays now render in repeat
            // form ([0; n]) instead of enumerated literals, so the
            // generated text diverges from the frozen Python
            // baseline by that spelling only (stdout still
            // byte-identical to the native golden).
            baseline: Baseline::Rust,
        },
        Case {
            name: "list_bif",
            src: format!("{}/exam/list_bif/list_bif.esa", REPO),
            golden: format!("{}/exam/list_bif/golden.txt", REPO),
            gen_dir: format!("{}/exam/list_bif/gen", REPO),
            // Rust (muse 48588): zero arrays now render in repeat
            // form ([0; n]) instead of enumerated literals, so the
            // generated text diverges from the frozen Python
            // baseline by that spelling only (stdout still
            // byte-identical to the native golden).
            baseline: Baseline::Rust,
        },
        Case {
            name: "match_depth",
            src: format!("{}/exam/match_depth/match_depth.esa", REPO),
            golden: format!("{}/exam/match_depth/golden.txt", REPO),
            gen_dir: format!("{}/exam/match_depth/gen", REPO),
            baseline: Baseline::Python,
        },
        Case {
            name: "str_bif",
            src: format!("{}/exam/str_bif/str_bif.esa", REPO),
            golden: format!("{}/exam/str_bif/golden.txt", REPO),
            gen_dir: format!("{}/exam/str_bif/gen", REPO),
            // Rust (muse 48588): zero arrays now render in repeat
            // form ([0; n]) instead of enumerated literals, so the
            // generated text diverges from the frozen Python
            // baseline by that spelling only (stdout still
            // byte-identical to the native golden).
            baseline: Baseline::Rust,
        },
        Case {
            name: "try2",
            src: format!("{}/exam/try2/try2.esa", REPO),
            golden: format!("{}/exam/try2/golden.txt", REPO),
            gen_dir: format!("{}/exam/try2/gen", REPO),
            baseline: Baseline::Python,
        },
    ];
    v.extend(crate::cases_early::cases_early());
    // G14: +18 (69 -> 87). C1 L14 receive leak, C2 L17 link
    // helpers, C3 records, C5 case catch-all not last, C6 case in
    // expression position, C7 is_* in expression position, C8
    // maps:get nested is_map (already passing), C9 empty map.
    // Rust baselines: the frozen Python translator refuses
    // seventeen of the eighteen (exit/1 4009 in the actor servers,
    // records 4002, case-expr 4012, maps 4001); the eighteenth,
    // case_catchall_mid, it emits with independent `if`s (the same
    // bug G13 fixed for error_map), so its exe prints "b" and "c"
    // while the golden is "b" alone — the Rust expected output is
    // the corrected else-if chain. The PLAN's "69 -> 86 (+17)"
    // counts the seventeen named there; rec_fn is the +1: its probe
    // passed full 4-stage on re-test (the tracer did not refuse),
    // so it is locked as a positive per the G13 C8 precedent.
    for n in [
        "recv_bind",
        "recv_tuple",
        "recv_multi",
        "link_client",
        "link_client_ret",
        "unlink_client",
        "monitor_client",
        "rec_basic",
        "rec_default",
        "rec_update",
        "rec_match",
        "rec_age",
        "rec_fn",
        "case_expr",
        "case_catchall_mid",
        "pred_expr",
        "maps_empty",
        "maps_nested_ismap",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G15: +12 (87 -> 99). K11 already-passing locks (5):
    // atom_literal_print, map_intkeys, map_strtolist, rec_print,
    // rec_update_nonvar. Implementation (7): K4 lists:nth/2
    // (nth_literal, nth_param, str_tokens_idx — the last also
    // retires the G13 string:tokens zero-placeholder, replaced by
    // a real nested array); K3 maps:keys/values on string maps
    // (map_strkeys, map_strvals — the result is a list of char
    // lists, not Bytes, so the nested-array form in
    // render_static_value carries it); K9 numeric predicates and
    // bare fun literal in expression position (pred_num — the
    // exam file also covers is_number/1, which the census probe
    // did not — pred_num, funlit_isfunc). All Rust baselines.
    for n in [
        "atom_literal_print",
        "map_intkeys",
        "map_strtolist",
        "rec_print",
        "rec_update_nonvar",
        "nth_literal",
        "nth_param",
        "str_tokens_idx",
        "map_strkeys",
        "map_strvals",
        "pred_num",
        "funlit_isfunc",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G16: +2 (99 -> 101). K9 guard is_number (numeric call sites)
    // and expression-position is_binary (guard_isnum_num,
    // expr_isbinary). Guard-position is_binary stays refused 4003
    // (neg_guard repurposed to it); the mixed numeric+atom
    // is_number probe q_guard_isnumber is pinned as negative
    // neg_guard_isnumber in G17 (4011; dual params cannot carry
    // atoms — same pre-existing limit as is_integer with an atom
    // call site). All Rust baselines.
    for n in ["guard_isnum_num", "expr_isbinary"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G18: +11 (101 -> 112). K1 map across function boundaries
    // (map_arg, map_arg_upd, map_ret, map_ret_put, map_arg_multi,
    // map_fwd, map_nested_arg, map_ret_var, map_id, map_ret_nested)
    // and the K4 static-index control (nth_static_rt_ok). The
    // nested-map return (map_ret_nested) passed the census four
    // stages with no double-free, so the shallow pair copy in
    // build_map_return_struct stands. All Rust baselines.
    for n in [
        "map_arg",
        "map_arg_upd",
        "map_ret",
        "map_ret_put",
        "map_arg_multi",
        "map_fwd",
        "map_nested_arg",
        "map_ret_var",
        "map_id",
        "map_ret_nested",
        "nth_static_rt_ok",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G20: +3 (128 -> 131). Item 1 maps:get 3+ deep copy incl.
    // helper-return classification (map_get_deep3, map_get_deep3b);
    // Item 2 binary literal map keys (map_bin_keys). All Rust
    // baselines.
    // G21: +2 (131 -> 133). Item 1 Bytes ordering via bytes_cmp
    // (bytes_ord); Item 2 mixed binary/non-binary fold by Erlang
    // term order (bytes_mixed). All Rust baselines.
    for n in ["bytes_ord", "bytes_mixed"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G23: +2 (133 -> 135). ByteSlice comparisons: slice vs Bytes /
    // slice ordering and equality via materialization (slice_cmp);
    // slice vs non-binary mixed fold by Erlang term order
    // (slice_mixed). All Rust baselines. The G23 string-as-byte-array
    // extension (PLAN-gate23 §2) was abolished by
    // DEF-ESA-DUAL-SLICE-BADMATCH: binary patterns on strings trap
    // at runtime (badmatch, as in Erlang); these cases take true
    // binary inputs and their goldens are native.
    for n in ["slice_cmp", "slice_mixed"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G24: +2 (135 -> 137). Dual (float/atom) vs Bytes: guarded
    // direct comparisons (dual_cmp: <, ==, /=, > both sides) and
    // the trace-Dual helper shape (dual_helper: guard-less helper
    // + two-param alignment shape, Dual vs ByteSlice). All Rust
    // baselines, native goldens (dual_helper takes true binary
    // inputs since DEF-ESA-DUAL-SLICE-BADMATCH abolished the G23
    // string extension).
    for n in ["dual_cmp", "dual_helper"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    for n in ["map_get_deep3", "map_get_deep3b", "map_bin_keys"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G19: +16 (112 -> 128). Item 1 runtime maps ops on parameter
    // maps (map_rt_keys, map_rt_values, map_rt_tolist, map_rt_size,
    // map_rt_iskey, map_rt_remove); Item 2 string-keyed maps as
    // parameters (map_rt_byteskey, map_rt_byteskey_size,
    // map_rt_byteskey_iskey); Item 3 nested map values in runtime
    // put (map_rt_put_nested); Item 4 cross-call-site inner-capacity
    // widening (map_rt_widen_cap); Item 5 guard is_binary
    // (guard_isbinary); Item 6 Bytes == and list printing
    // (bytes_eq, bytes_list_print, list_str, list_nested). The
    // runtime list-return machinery also fixed three pre-existing
    // shared gaps (helper functions returning maps:keys/to_list/
    // is_key on static maps failed the same way). All Rust baselines.
    for n in [
        "map_rt_keys",
        "map_rt_values",
        "map_rt_tolist",
        "map_rt_size",
        "map_rt_iskey",
        "map_rt_remove",
        "map_rt_byteskey",
        "map_rt_byteskey_size",
        "map_rt_byteskey_iskey",
        "map_rt_put_nested",
        "map_rt_widen_cap",
        "guard_isbinary",
        "bytes_eq",
        "bytes_list_print",
        "list_str",
        "list_nested",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G25: +9 (137 -> 146). Tri three-form params (tri_param,
    // tri_helper), is_number via Tri (guard_isnumber), binary/list
    // union (guard_isbinary_mixed, guard_isbinary_helper), Bytes
    // keys/values op consumed by length (keys_len, values_len),
    // Dual returns (dual_ret, dual_ret_helper). All Rust baselines.
    for n in [
        "tri_param",
        "tri_helper",
        "guard_isnumber",
        "guard_isbinary_mixed",
        "guard_isbinary_helper",
        "keys_len",
        "values_len",
        "dual_ret",
        "dual_ret_helper",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G26: +1 (146 -> 147). Item A maps:keys on a string-keyed
    // runtime (parameter) map returned from a helper (keys_ret),
    // consumed by length/1. All Rust baselines.
    for n in ["keys_ret"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G27: +2 (147 -> 149). (A) Dual return runtime ordering
    // (dual_ret_order) and (B) unguarded arithmetic
    // (dual_ret_arith). All Rust baselines.
    for n in ["dual_ret_order", "dual_ret_arith"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G28: +2 (149 -> 151). List equality (==, /=) element-wise
    // (list_eq, list_eq_rt). A third positive (list_eq_bytes) was
    // planned but dropped: SLA arrays cannot hold Bytes payloads
    // (base layer; see RESULT-gate28.md). All Rust baselines.
    for n in ["list_eq", "list_eq_rt"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G29: +2 (151 -> 153). Lexicographic list ordering (<, =<, >, >=)
    // (list_ord, list_ord_rt). Atom-element and nested-list-element
    // ordering stay refused 4012 (see neg_list_ord_atom,
    // neg_list_ord_nested); [] literal lines omitted (SLA cannot
    // infer an empty array literal type). All Rust baselines.
    for n in ["list_ord", "list_ord_rt"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G30: +3 (153 -> 156). String comparison completion (str_cmp_rt,
    // str_exact, str_exact_rt). Guard string comparison stays refused
    // 4012 (see neg_str_guard_ord, neg_str_guard_eq); mixed int/float
    // =:= stays refused (see neg_str_exact_mixed). All Rust baselines.
    for n in ["str_cmp_rt", "str_exact", "str_exact_rt"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G31: +2 (156 -> 158). Bytes-element list equality (list_eq_bytes,
    // list_eq_bytes_rt). DEF-BYTES-ARR (plugin 87b451bc) unblocked the
    // G28-pending case; nested Bytes lists stay refused 4012 (see
    // neg_list_eq_bytes_nested; retired in G32, see
    // list_nest_eq_bytes). All Rust baselines.
    for n in ["list_eq_bytes", "list_eq_bytes_rt"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G32: +3 (158 -> 161). Nested list equality (list_nest_eq,
    // list_nest_eq_bytes, list_nest_exact). Static-length forms only
    // (muse #32393); mk/param/var direct forms stay refused 4012
    // (see neg_nest_param). Nested ordering stays refused (see
    // neg_nest_ord, neg_nest_bytes_ord). All Rust baselines.
    for n in ["list_nest_eq", "list_nest_eq_bytes", "list_nest_exact"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G33: +3 (161 -> 164). Nested list ordering (list_nest_ord,
    // list_nest_ord_bytes, list_nest_ord_rt). Static-length forms
    // only (muse #32855, scope per #32393); mk/param/var direct
    // forms stay refused 4012 (see neg_nest_ord_mk,
    // neg_nest_ord_bytes_mk). All Rust baselines.
    for n in ["list_nest_ord", "list_nest_ord_bytes", "list_nest_ord_rt"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G34: +5 (164 -> 169). Nested list equality, direct forms
    // (mk/param/var, ordinary + Bytes, runtime inner lengths;
    // muse #33162). Retires neg_nest_param. Ordering direct forms
    // stay refused (see neg_nest_ord_mk, neg_nest_ord_bytes_mk).
    // All Rust baselines.
    for n in [
        "list_nest_eq_mk",
        "list_nest_eq_bytes_mk",
        "list_nest_eq_param",
        "list_nest_eq_var",
        "list_nest_eq_mixed",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G35: +5 (169 -> 174). Nested list ordering, direct forms
    // (mk/param/var, ordinary + Bytes, runtime inner lengths;
    // muse #33731). Retires neg_nest_ord_mk and
    // neg_nest_ord_bytes_mk. All Rust baselines.
    for n in [
        "list_nest_ord_mk",
        "list_nest_ord_bytes_mk",
        "list_nest_ord_param",
        "list_nest_ord_var",
        "list_nest_ord_mixed",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }

    // G36: +5 (174 -> 179) ordering, +1 (179 -> 180) equality
    // spillover (muse #34150 (a)). Nested list ordering, runtime cons
    // ([H1,..,Hk | T], tail not statically known, ordinary +
    // Bytes, arbitrary depth; muse #34015). Retires
    // neg_nest_ord_cons and neg_nest_eq_cons. All Rust baselines.
    for n in [
        "list_nest_ord_cons",
        "list_nest_ord_cons_bytes",
        "list_nest_ord_cons_param",
        "list_nest_ord_cons_var",
        "list_nest_ord_cons_deep",
        "list_nest_eq_cons",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G37: +6 (180 -> 186) atom-element ordering, literal/var
    // forms (statik rank expansion), + =:= mixed exact equality.
    // Retires neg_list_ord_atom and neg_str_exact_mixed; adds
    // neg_nest_ord_atom_param (runtime atoms still refuse).
    // Scope per muse #34344 (a). All Rust baselines.
    for n in [
        "list_ord_atom",
        "list_nest_ord_atom",
        "list_nest_eq_atom",
        "list_nest_ord_atom_var",
        "list_exact_mixed",
        "list_exact_mixed_eq",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G38: +4 (186 -> 190) call-boundary atom collapse (A1: mk
    // ord/eq + scalar t1 with @test) and heterogeneous inner-list
    // equality (B1: mk hetero). Retires neg_nest_ord_atom_direct
    // and neg_nest_eq_atom_direct. Scope per muse #34595. All Rust
    // baselines.
    for n in [
        "list_nest_ord_atom_mk",
        "list_nest_eq_atom_mk",
        "list_atom_scalar",
        "list_nest_eq_atom_hetero",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G39: +6 (190 -> 196) heterogeneous inner-list ordering
    // (per-position three-way walk, same atom rank table as G37),
    // runtime cons with a fixed-length hetero element (D1), and
    // hetero =:= (zero implementation: the G38 hetero path, exact
    // arm); the 6th case is the h_param check item promoted to a
    // case (hetero list as a function parameter, ==), exe matches
    // BEAM. Scope per muse #35254. All Rust baselines.
    for n in [
        "list_nest_ord_hetero",
        "list_nest_ord_hetero_le",
        "list_nest_eq_hetero_cons",
        "list_nest_eq_hetero_cons_tail",
        "list_nest_eq_hetero_exact",
        "list_nest_eq_hetero_param",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G40: +3 (195 -> 198) G39 remainder item 4: coerce capacity
    // mismatch 4011 (copy-loop coercion of a non-literal list head),
    // non-literal head double-use UseAfterMove (clone before cons),
    // and variable-forwarded mk parameter as ordering 4012 (module
    // atom-universe fallback in atom_ord_pairs). Each case prints
    // both directions (true/false), exe matches BEAM. Scope per
    // muse #35889. All Rust baselines.
    for n in [
        "list_coerce_var_len",
        "list_move_head_reuse",
        "list_ord_mk_param",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G41: +6 (198 -> 204) census-backlog trio: guard string
    // comparison unrolled to a pure expression (list_guard_str_eq,
    // list_guard_str_ord; var-vs-var still refuses, see
    // neg_str_guard_varvar), Bytes-vs-number list equality and
    // exactness folding false (list_eq_bytes_mixed,
    // list_exact_bytes_mixed; the nest head fold consults statiks
    // so equal Bytes lists compare true), and Dual arithmetic in
    // andalso/orelse right operands deferred behind a branch
    // (list_dual_andalso, list_dual_orelse). Scope per muse #36181.
    // All Rust baselines.
    for n in [
        "list_guard_str_eq",
        "list_guard_str_ord",
        "list_eq_bytes_mixed",
        "list_exact_bytes_mixed",
        "list_dual_andalso",
        "list_dual_orelse",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G49 (muse #40810, PLAN e7cc99b): empty-list repeat form (A),
    // maps:get empty-string value (B), boolean dispatch (C). Rust baselines.
    for n in ["f64_empty", "atom_empty", "i64_empty",
              "map_get_empty", "bool_disp", "case_bool"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G50 (muse #40998, PLAN 6ec8b7c): empty map (A), print `{}` literals
    // (A2), record field comparison (B). Rust baselines.
    for n in ["map_empty", "map_empty_put", "print_fmt_braces",
              "print_s_braces", "rec_str_cmp", "rec_list_cmp"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    v.extend(crate::cases_late::cases_late());
    v
}
