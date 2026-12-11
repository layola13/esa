use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT: AtomicUsize = AtomicUsize::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        loop {
            let dir = std::env::temp_dir().join(format!(
                "esa-int-match-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create scratch: {e}"),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn emit(case: &str) -> String {
    emit_fixture("integer-match", case)
}

fn fixture_path(suite: &str, case: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../harness/probes")
        .join(suite)
        .join(format!("{case}.esa"))
}

fn emit_fixture(suite: &str, case: &str) -> String {
    let input = fixture_path(suite, case);
    let scratch = Scratch::new();
    let out = scratch.0.join("case.sla");
    let result = Command::new(env!("CARGO_BIN_EXE_esa"))
        .arg(input)
        .arg("-o")
        .arg(&out)
        .current_dir(&scratch.0)
        .output()
        .expect("run ESA");
    assert!(
        result.status.success(),
        "{case}: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    fs::read_to_string(out).expect("read emitted SLA")
}

fn main_body(text: &str) -> &str {
    let (_, after) = text.split_once("fn main() -> i32 {").unwrap();
    after.split_once("\n}").unwrap().0
}

#[test]
fn matching_literal_has_no_failure_check() {
    let sla = emit("q_match_equal");
    let body = main_body(&sla);
    assert!(body.contains("kept"));
    assert!(!body.contains("badmatch"));
}

#[test]
fn wrong_integer_or_float_does_not_fall_through_silently() {
    for case in ["q_match_fail", "q_match_float"] {
        let sla = emit(case);
        let body = main_body(&sla);
        let failure = body.find("panic(").expect("runtime failure path");
        let after = body.find("continued").expect("later statement emitted");
        assert!(failure < after);
    }
}

#[test]
fn runtime_rhs_is_checked_once_and_match_produces_its_value() {
    let sla = emit("q_match_once");
    let (_, checked) = sla.split_once("fn checked(").unwrap();
    let body = checked.split_once("\n}").unwrap().0;
    assert_eq!(body.matches("amount(").count(), 1, "{body}");
    assert!(body.contains("!= 1 { panic("), "{body}");
    assert!(body.contains("return "), "{body}");
}

#[test]
fn repeated_binding_checks_match_without_overwriting_original() {
    let bad = emit_fixture("repeated-match", "q_rebind_bad");
    let body = main_body(&bad);
    assert!(body.contains("if 1 != 2 { panic("));
    assert!(body.contains("println(\"continued {}\", 1)"));
    let equal = emit_fixture("repeated-match", "q_rebind_exact");
    assert!(!main_body(&equal).contains("badmatch"));
}

#[test]
fn repeated_float_literals_check_exact_kind_and_sign() {
    for case in ["q_rebind_wrong_number_kind", "q_rebind_signed_zero"] {
        let sla = emit_fixture("repeated-match", case);
        assert!(main_body(&sla).contains("// badmatch"), "{case}");
        assert!(!sla.contains("@test"), "{case}: no positive replay after known failure");
    }
}

#[test]
fn repeated_dynamic_rhs_is_materialized_before_matching() {
    let sla = emit_fixture("repeated-match", "q_rebind_rhs_once");
    let (_, checked) = sla.split_once("fn checked(").unwrap();
    let body = checked.split_once("\n}").unwrap().0;
    assert_eq!(body.matches("observe(").count(), 1, "{body}");
    assert!(body.find("observe(").unwrap() < body.find("// badmatch").unwrap());
}

fn literal_boolean_branches(body: &str) -> Vec<bool> {
    body.lines()
        .filter_map(|line| match line.trim() {
            "if true {" => Some(true),
            "if false {" => Some(false),
            _ => None,
        })
        .collect()
}

#[test]
fn array_storage_is_not_an_erlang_list_tag() {
    let binary = emit_fixture("binary-kind", "q_binary_bound_predicates");
    assert_eq!(
        literal_boolean_branches(main_body(&binary)),
        [true, false, false, true]
    );
    let converted = emit_fixture("binary-kind", "q_binary_conversion");
    assert_eq!(
        literal_boolean_branches(main_body(&converted)),
        [false, true]
    );
}

#[test]
fn bound_and_empty_binary_byte_sizes_are_supported() {
    let sla = emit_fixture("binary-kind", "q_binary_byte_size");
    assert!(main_body(&sla).contains("println(\"{} {}\", 2, 0);"));
}

#[test]
fn bound_nonprintable_binary_uses_binary_argument_slot() {
    let sla = emit_fixture("binary-kind", "q_binary_guard_order");
    let body = main_body(&sla);
    assert!(body.contains("classify(false,"));
    assert!(body.contains("classify(true,"));
    assert!(body.contains(", 255u8);"));
}

#[test]
fn dynamic_float_match_checks_numeric_value_then_signed_zero() {
    let sla = emit_fixture("repeated-float", "q_rebind_float_equal");
    assert!(sla.contains(r#"@import "sa_std/core/num/math.sai""#));
    let (_, checked) = sla.split_once("fn checked(").unwrap();
    let body = checked.split_once("\n}").unwrap().0;
    assert_eq!(body.matches("observe(").count(), 1, "{body}");
    let rhs = body.find("observe(").unwrap();
    let compare = body.find("if a !=").unwrap();
    let zero_branch = body.find("else if a == 0.0").unwrap();
    let sign_check = body.find("sa_math_atan2(a, -1.0)").unwrap();
    assert!(rhs < compare && compare < zero_branch && zero_branch < sign_check);
    assert_eq!(body.matches("sa_math_atan2(").count(), 2, "{body}");
    assert!(sign_check < body.find("return ").unwrap());
}

#[test]
fn float_match_with_known_nonzero_operand_needs_no_math_contract() {
    let sla = emit_fixture("repeated-float", "q_rebind_float_nonzero_literal");
    assert!(sla.contains("if a != 2.5 { panic("));
    assert!(!sla.contains("sa_math_atan2"));
    assert!(!sla.contains("core/num/math.sai"));
}

#[test]
fn dynamic_float_match_does_not_call_a_shadowing_source_function() {
    let scratch = Scratch::new();
    let input = scratch.0.join("q_float_shadow.esa");
    fs::write(&input, r#"
-module(q_float_shadow).
-export([main/0]).
sa_math_atan2() -> 7.
checked(A, B) -> A = B.
main() -> checked(0.0, 0.0), sa_math_atan2().
"#).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_esa"))
        .arg(input)
        .arg("-o")
        .arg(scratch.0.join("case.sla"))
        .current_dir(&scratch.0)
        .output()
        .expect("run ESA");
    assert_eq!(result.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&result.stderr)
            .contains("[ERLSA-4012] source function sa_math_atan2 conflicts with exact float match"),
        "{:?}", result.stderr
    );
}

#[test]
fn format_arguments_finish_in_order_before_printing() {
    for (case, markers) in [
        ("q_format_direct", &["mark(1)", "mark(2)", "println(\"outer:"] as &[_]),
        ("q_format_late_prelude", &["mark(2)", "items(5)", "println(\"values:"]),
        ("q_format_nested", &["mark(1)", "mark(2)", "mark(3)", "mark(4)", "combine(", "println("]),
        ("q_fmt_atom_call", &["mark(3)", "announce()", "println("]),
        ("q_fmt_tuple_call", &["pair(8)", "println("]),
        ("q_format_folded_predicate", &["mark(1)", "mark(2)", "println("]),
        ("q_format_static_chars", &["label(65)", "label(66)", "label(67)", "text()", "println("]),
    ] {
        let sla = emit_fixture("format-order", case);
        let main = main_body(&sla);
        let mut previous = 0;
        for marker in markers {
            assert_eq!(main.matches(marker).count(), 1, "{case}: {main}");
            let position = main.find(marker).unwrap();
            assert!(previous <= position, "{case}: {main}");
            previous = position;
        }
    }
}

#[test]
fn format_reads_a_bound_scalar_without_repeating_its_call() {
    let sla = emit_fixture("format-order", "q_format_binding");
    let main = main_body(&sla);
    let first = main.find("mark(3)").unwrap();
    let between = main.find("println(\"between\")").unwrap();
    let second = main.find("mark(4)").unwrap();
    let outer = main.find("println(\"bound:").unwrap();
    assert!(first < between && between < second && second < outer, "{main}");
    assert_eq!(main.matches("mark(3)").count(), 1, "{main}");
    assert_eq!(main.matches("mark(4)").count(), 1, "{main}");
}

#[test]
fn format_does_not_start_before_a_failing_argument() {
    let sla = emit_fixture("format-order", "q_format_failed_arg");
    let main = main_body(&sla);
    let first = main.find("mark(1)").unwrap();
    let second = main.find("check(2)").unwrap();
    let outer = main.find("println(\"outer:").unwrap();
    assert!(first < second && second < outer, "{main}");
}

#[test]
fn write_format_uses_numeric_slots_for_known_charlists() {
    let sla = emit_fixture("format-write", "q_fmt_charlist_w");
    let main = main_body(&sla);
    assert!(main.contains("println(\"p=\\\"ab\\\"\");"), "{main}");
    assert!(main.contains("println(\"w=[{},{}]\""), "{main}");
    assert!(main.contains("println(\"s=ab\");"), "{main}");
}

#[test]
fn write_format_prepares_effectful_charlists_once_and_in_order() {
    let sla = emit_fixture("format-write", "q_fmt_charlist_write_effects");
    let main = main_body(&sla);
    let mut previous = 0;
    for marker in ["first()", "second()", "mark(69)", "mark(70)", "mark(71)", "println(\"outer"] {
        assert_eq!(main.matches(marker).count(), 1, "{main}");
        let position = main.find(marker).unwrap();
        assert!(previous <= position, "{main}");
        previous = position;
    }
}

#[test]
fn literal_and_bound_charlists_have_known_write_shape_in_local_functions() {
    let sla = emit_fixture("format-write", "q_fmt_charlist_in_fn");
    let (_, render) = sla.split_once("fn render(").unwrap();
    let body = render.split_once("\n}").unwrap().0;
    assert!(body.contains("println(\"inner [{},{}] [{}]\""), "{body}");
}

#[test]
fn write_format_keeps_numeric_charlists_inside_literal_tuples() {
    let sla = emit_fixture("format-write-tuple", "q_fmt_write_tuple_literals");
    let main = main_body(&sla);
    assert!(main.contains("println(\"p={tag,\\\"ab\\\",\\\"CD\\\"}\");"), "{main}");
    assert!(main.contains("println(\"w={tag,[{},{}],[{},{}]}\""), "{main}");
    assert!(main.contains("println(\"s=ab\");"), "{main}");
}

#[test]
fn write_format_keeps_effect_order_inside_literal_tuples() {
    let sla = emit_fixture("format-write-tuple", "q_fmt_write_tuple_effects");
    let main = main_body(&sla);
    let mut previous = 0;
    for marker in ["word()", "mark(67)", "mark(68)", "mark(3)", "println(\"outer:"] {
        assert_eq!(main.matches(marker).count(), 1, "{main}");
        let position = main.find(marker).unwrap();
        assert!(previous <= position, "{main}");
        previous = position;
    }
}

#[test]
fn a_closed_display_only_tuple_binding_preserves_each_print_style() {
    let sla = emit_fixture("format-write-bound-tuple", "q_fmt_write_bound_tuple");
    let main = main_body(&sla);
    assert!(main.contains("println(\"p={wrap,\\\"ab\\\"}\");"), "{main}");
    assert!(main.contains("println(\"w={wrap,[{},{}]}\""), "{main}");
}

#[test]
fn the_bound_tuple_display_does_not_add_an_unrequested_newline() {
    let sla = emit_fixture("format-write-bound-tuple", "q_fmt_exact_bound_no_newline");
    let main = main_body(&sla);
    assert!(main.contains("= format(\"{wrap,[{},{}]}\""), "{main}");
    assert!(main.contains("sa_print_bytes("), "{main}");
    assert!(!main.contains("println("), "{main}");
}

#[test]
fn a_display_only_tuple_does_not_repeat_effectful_format_operands() {
    let sla = emit_fixture("format-write-bound-tuple", "q_fmt_write_bound_tuple_no_nl_effects");
    let main = main_body(&sla);
    let mut previous = 0;
    for marker in ["mark(5)", "mark(6)", "format(\"outer:", "sa_print_bytes(", "println(\"|p="] {
        assert_eq!(main.matches(marker).count(), 1, "{main}");
        let position = main.find(marker).unwrap();
        assert!(previous <= position, "{main}");
        previous = position;
    }
}

#[test]
fn a_tuple_with_effectful_initialization_or_an_escape_still_needs_a_layout() {
    for case in ["q_fmt_write_bound_tuple_effect_rhs", "q_fmt_write_bound_tuple_escape"] {
        let input = fixture_path("format-write-bound-tuple-boundaries", case);
        let scratch = Scratch::new();
        let out = scratch.0.join("case.sla");
        let result = Command::new(env!("CARGO_BIN_EXE_esa"))
            .arg(input)
            .arg("-o")
            .arg(&out)
            .current_dir(&scratch.0)
            .output()
            .expect("run ESA");
        assert_eq!(result.status.code(), Some(2), "{case}");
        assert_eq!(
            String::from_utf8_lossy(&result.stderr),
            "[ERLSA-4012] tuple literal without a target struct\n",
            "{case}"
        );
        assert!(!out.exists(), "{case}: emitted a partial tuple lowering");
    }
}

#[test]
fn a_literal_map_atom_result_keeps_its_tag_for_runtime_consumers() {
    let sla = emit_fixture("lists-map-literal", "q_lists_map_int_atom_branch");
    let main = main_body(&sla);
    assert!(main.contains("if true {\n        println(\"atom\");"), "{main}");
    assert!(main.contains("[1, 1, 1][0] == 1"), "{main}");
}

#[test]
fn literal_map_uses_each_result_type_in_the_existing_list_layout() {
    let uniform = emit_fixture("lists-map-literal", "q_lists_map_atom_int_capture");
    assert!(main_body(&uniform).contains("= [7, 7, 7];"), "{uniform}");
    let mixed = emit_fixture("lists-map-literal", "q_lists_map_atom_int_case_literal");
    let main = main_body(&mixed);
    assert!(main.contains("println(\"[{},two,{}]\""), "{main}");
    assert!(main.contains("println(\"atom-higher\");"), "{main}");
}

#[test]
fn unproven_map_shapes_and_flat_heterogeneous_equality_are_still_refused() {
    for (case, reason) in [
        ("q_lists_map_value_mix_original", "fun body return type depends on element value"),
        ("q_lists_map_atom_int_mix", "mixed result shapes for describe/1"),
        ("q_lists_map_atom_int_local", "lists:map/2 result type not supported"),
        ("q_lists_map_nonliteral_source", "case in expression position is only supported"),
        ("q_lists_map_hetero_exact_boundary", "equality comparison on lists not supported"),
    ] {
        let input = fixture_path("lists-map-literal-boundaries", case);
        let scratch = Scratch::new();
        let out = scratch.0.join("case.sla");
        let result = Command::new(env!("CARGO_BIN_EXE_esa"))
            .arg(input)
            .arg("-o")
            .arg(&out)
            .current_dir(&scratch.0)
            .output()
            .expect("run ESA");
        assert_eq!(result.status.code(), Some(2), "{case}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.starts_with("[ERLSA-4012] ") && stderr.contains(reason), "{case}: {stderr}");
        assert!(!out.exists(), "{case}: emitted a partial map lowering");
    }
}

#[test]
fn binary_literal_record_field_emits_as_bytes() {
    // q_g52_t18b: a binary literal in a record field keeps its
    // Value::Bytes tag; record lowering must store it as Bytes
    // instead of refusing it as a list value.
    let sla = emit_fixture("binary-kind", "q_binary_record_field");
    assert!(sla.contains("struct Rec_s"), "{sla}");
    assert!(sla.contains("bytes_eq"), "{sla}");
}
