//! Early-gate exam cases (G4-G13), split out of cases.rs
//! (700-line file cap). Order and content identical to the
//! pre-split cases(); G14+ stays in cases.rs.

use crate::cases::{Baseline, Case, REPO};

/// G4-G13 cases, in original order.
pub fn cases_early() -> Vec<Case> {
    let mut v = vec![
        // G4: +8 (14 -> 22).
        Case {
            name: "tag_nested",
            src: format!("{}/exam/tag_nested/tag_nested.esa", REPO),
            golden: format!("{}/exam/tag_nested/golden.txt", REPO),
            gen_dir: format!("{}/exam/tag_nested/gen", REPO),
            // Rust: nested-tuple tag fix (item 1); the frozen Python
            // translator has the same bug and emits the contradictory
            // `inp.tag == 1 && inp.tag == 2` condition.
            baseline: Baseline::Rust,
        },
        Case {
            name: "tag_two",
            src: format!("{}/exam/tag_two/tag_two.esa", REPO),
            golden: format!("{}/exam/tag_two/golden.txt", REPO),
            gen_dir: format!("{}/exam/tag_two/gen", REPO),
            // Rust: per-function clause_conds fix (item 1); Python
            // shares the shared-slot bug, so its output drops f's
            // LenEq/HeadEq conditions.
            baseline: Baseline::Rust,
        },
        Case {
            name: "clauses_guard",
            src: format!("{}/exam/clauses_guard/clauses_guard.esa", REPO),
            golden: format!("{}/exam/clauses_guard/golden.txt", REPO),
            gen_dir: format!("{}/exam/clauses_guard/gen", REPO),
            // Rust: `=:=` guard (item 2); the frozen Python parser
            // cannot parse `=:=` (same trailing-space quirk the Rust
            // parser had before this gate's fix).
            baseline: Baseline::Rust,
        },
        Case {
            name: "case_deep",
            src: format!("{}/exam/case_deep/case_deep.esa", REPO),
            golden: format!("{}/exam/case_deep/golden.txt", REPO),
            gen_dir: format!("{}/exam/case_deep/gen", REPO),
            // Rust: case deep tuple/list patterns (item 2); Python
            // refuses them 4014.
            baseline: Baseline::Rust,
        },
        Case {
            name: "fun_lists",
            src: format!("{}/exam/fun_lists/fun_lists.esa", REPO),
            golden: format!("{}/exam/fun_lists/golden.txt", REPO),
            gen_dir: format!("{}/exam/fun_lists/gen", REPO),
            // Rust: lists:map/2 + lists:filter/2 (item 3); Python
            // refuses them 4010.
            baseline: Baseline::Rust,
        },
        Case {
            name: "fun_capture",
            src: format!("{}/exam/fun_capture/fun_capture.esa", REPO),
            golden: format!("{}/exam/fun_capture/golden.txt", REPO),
            gen_dir: format!("{}/exam/fun_capture/gen", REPO),
            // Rust: `fun name/arity` capture (item 3); Python refuses
            // the capture 4007 (and 4011 for the uncaptured function).
            baseline: Baseline::Rust,
        },
        Case {
            name: "comp_basic",
            src: format!("{}/exam/comp_basic/comp_basic.esa", REPO),
            golden: format!("{}/exam/comp_basic/golden.txt", REPO),
            gen_dir: format!("{}/exam/comp_basic/gen", REPO),
            // Rust (muse 48588): zero arrays now render in repeat
            // form ([0; n]) instead of enumerated literals, so the
            // generated text diverges from the frozen Python
            // baseline by that spelling only (stdout still
            // byte-identical to the native golden).
            baseline: Baseline::Rust,
        },
        Case {
            name: "comp_sum",
            src: format!("{}/exam/comp_sum/comp_sum.esa", REPO),
            golden: format!("{}/exam/comp_sum/golden.txt", REPO),
            gen_dir: format!("{}/exam/comp_sum/gen", REPO),
            baseline: Baseline::Python,
        },
        // G5: +8 (22 -> 30). All Rust baselines: the frozen Python
        // translator has no mailbox model (multi-clause receive,
        // after, link/monitor/trap_exit are all refused there).
        Case {
            name: "sel_multi",
            src: format!("{}/exam/sel_multi/sel_multi.esa", REPO),
            golden: format!("{}/exam/sel_multi/golden.txt", REPO),
            gen_dir: format!("{}/exam/sel_multi/gen", REPO),
            // Rust: multi-clause selective receive (item 1).
            baseline: Baseline::Rust,
        },
        Case {
            name: "sel_guard",
            src: format!("{}/exam/sel_guard/sel_guard.esa", REPO),
            golden: format!("{}/exam/sel_guard/golden.txt", REPO),
            gen_dir: format!("{}/exam/sel_guard/gen", REPO),
            // Rust: guard-split receive clauses (item 1).
            baseline: Baseline::Rust,
        },
        Case {
            name: "sel_skip",
            src: format!("{}/exam/sel_skip/sel_skip.esa", REPO),
            golden: format!("{}/exam/sel_skip/golden.txt", REPO),
            gen_dir: format!("{}/exam/sel_skip/gen", REPO),
            // Rust: non-matching message stays queued, later message
            // skips past it (item 1).
            baseline: Baseline::Rust,
        },
        Case {
            name: "sel_after",
            src: format!("{}/exam/sel_after/sel_after.esa", REPO),
            golden: format!("{}/exam/sel_after/golden.txt", REPO),
            gen_dir: format!("{}/exam/sel_after/gen", REPO),
            // Rust: main-side after 0 + after 100 timeouts (item 1).
            baseline: Baseline::Rust,
        },
        Case {
            name: "sel_after_inf",
            src: format!("{}/exam/sel_after_inf/sel_after_inf.esa", REPO),
            golden: format!("{}/exam/sel_after_inf/golden.txt", REPO),
            gen_dir: format!("{}/exam/sel_after_inf/gen", REPO),
            // Rust: after infinity with a matching message (item 1).
            baseline: Baseline::Rust,
        },
        Case {
            name: "trap_exit",
            src: format!("{}/exam/trap_exit/trap_exit.esa", REPO),
            golden: format!("{}/exam/trap_exit/golden.txt", REPO),
            gen_dir: format!("{}/exam/trap_exit/gen", REPO),
            // Rust: link + trap_exit + normal exit (items 2-3).
            baseline: Baseline::Rust,
        },
        Case {
            name: "mon_down",
            src: format!("{}/exam/mon_down/mon_down.esa", REPO),
            golden: format!("{}/exam/mon_down/golden.txt", REPO),
            gen_dir: format!("{}/exam/mon_down/gen", REPO),
            // Rust: monitor + DOWN on exit(boom) (item 2).
            baseline: Baseline::Rust,
        },
        Case {
            name: "unlink_demo",
            src: format!("{}/exam/unlink_demo/unlink_demo.esa", REPO),
            golden: format!("{}/exam/unlink_demo/golden.txt", REPO),
            gen_dir: format!("{}/exam/unlink_demo/gen", REPO),
            // Rust: unlink + demonitor, no EXIT/DOWN (items 2-3).
            baseline: Baseline::Rust,
        },
    ];
    // G6: +5 (30 -> 35). All Rust baselines: the frozen Python
    // translator has no mailbox model (multi-clause receive, after,
    // receive-as-value, link/monitor/trap_exit are all refused there).
    for n in ["after_wait_hit", "after_wait_timeout", "after_inf_wait", "after_inf_end", "fan_sum"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G7 item A: +2 (35 -> 37). Main-side receive-after true wait:
    // the server replies late (self-send + next-round reply) and
    // main waits after 5 / after infinity for it. Rust baselines:
    // the frozen Python translator has no mailbox model.
    for n in ["main_after_wait", "main_after_inf"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G7 item B: +2 (37 -> 39). Receive-as-value in client
    // functions: the client collects the server reply from the
    // caller's mailbox (MbRet threads the updated mailbox back) and
    // returns it; main prints it. Rust baselines: the frozen Python
    // translator has no mailbox model.
    for n in ["client_recv", "client_two"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G7 item C: +3 (39 -> 42). Non-trap abnormal exit kills main:
    // the linked worker's exit(boom) ends main with the reason code
    // printed (ruling A); trap and normal-exit controls keep native
    // goldens. Rust baselines: the frozen Python translator has no
    // mailbox model (link/monitor/trap_exit are all refused there).
    for n in ["kill_boom", "trap_boom", "link_normal"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G8: +3 (42 -> 45). Parameter runtime representation (D):
    // D1 tuple parameter as (tag, payload), D2 list parameter as
    // (arr, len). Rust baselines: the frozen Python translator
    // refuses both shapes 4012 (TupleVal has no rendering; a list
    // parameter has no array pair).
    for n in ["tuple_param", "list_param_head", "list_param_sum"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G9: +3 (45 -> 48). Value-representation typing (L6 + L8):
    // L6 tagchain field typing (Atom joins into I64 as code),
    // L8 dual-param triple slots (int slot, float slot, flag).
    // Rust baselines: the frozen Python translator refuses the
    // tagchain shape 4011 and mistranslates dual float values
    // (passes 0 in the i64 slot) the same way the old Rust code did.
    for n in ["tag_chain", "dual_float", "dual_guard_order"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G10: +1 (48 -> 49). L7 other_tag fallback mis-trigger: a struct
    // function with a tag-less guarded clause; tuple-literal call
    // sites only (a non-struct call site is refused 4011, see
    // neg_tagless_fallback). Rust baseline: the frozen Python
    // translator cannot parse `=:=` guards (same as clauses_guard).
    for n in ["tagless_guard"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G11: +5 (49 -> 54). Cross-eval 4012 gaps, now implemented:
    // accumulator return derivation (sum100k/nested), deep
    // evaluator (strcat/bubble sizes), scalar list patterns +
    // runtime cons + list-returning scalar fns
    // (bubble/wordfreq). Rust baselines: the frozen Python
    // translator refuses all five (4012) the same way the old
    // Rust code did; each .esa is byte-identical to its cross/
    // source (muse #26503: no reshaping).
    for n in ["x_sum100k", "x_nested", "x_strcat", "x_bubble", "x_wordfreq"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G12: +2 (54 -> 56). Fresh gap census (PLAN-gate12.md):
    // C1 listrec out-struct as a list value (length/lists:sum/
    // map source), C2 string:len/1 + string:concat/2. Rust
    // baselines: the frozen Python translator refuses both shapes
    // (listrec result is not a list there; string:* is 4010).
    for n in ["listrec_len", "str_len_concat"] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    // G13: +13 (56 -> 69). C1 conv BIFs, C2 numeric BIFs, C3 tuple
    // BIFs, C4 lists/string BIFs, C5 guard BIFs, C6 ~s, C7 remote
    // fun capture, C8 try..of, C9 spawn_link/monitor, K2 maps
    // (sorted assoc-list, muse #26801 ruling A). Rust baselines:
    // the frozen Python translator refuses all thirteen (BIFs 4011,
    // remote calls 4010, maps 4001/4010, try..of and fun capture
    // unimplemented there). The PLAN's "56 -> 66 (+10)" counts the
    // ten C1-C9 cases; the three K2 cases are the +3 the PLAN adds
    // when ruling A lands, so the total is 69 (the a_temp known base
    // defect is not counted in the gate calibre).
    for n in [
        "conv_bifs",
        "num_bifs",
        "tuple_bifs",
        "list_bifs",
        "str_tokens",
        "guard_bifs",
        "fmt_sw",
        "fun_capture_remote",
        "try_of",
        "spawn_link_monitor",
        "maps_basic",
        "maps_literal",
        "maps_nested",
    ] {
        v.push(Case {
            name: n,
            src: format!("{}/exam/{}/{}.esa", REPO, n, n),
            golden: format!("{}/exam/{}/golden.txt", REPO, n),
            gen_dir: format!("{}/exam/{}/gen", REPO, n),
            baseline: Baseline::Rust,
        });
    }
    v
}
