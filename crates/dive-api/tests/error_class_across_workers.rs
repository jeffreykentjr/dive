//! An error on the first state of a temporal check reports the same result at
//! every worker count (#1456).
#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "pinned worker-count controls"
)]
use dive_api::trace::{SpecModel, TraceOptions};
use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

const WIDTHS: [usize; 3] = [2, 4, 8];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The `Row*`/`MinChoose*` models whose first source row fails with TLC's
/// GENERAL 1000, pinned by the `fairness-primary` goldens.
const SOURCE_ROW_ERRORS: [&str; 5] = [
    "MinChooseFair",
    "MinChooseFairSafeNext",
    "RowActionBeforeState",
    "RowSelfThenError",
    "RowStateAfterQuietAction",
];

/// The type-error models whose row error has no certified TLC class, and its
/// code. TLC exits 255.
const UNCERTIFIED_ROW_ERRORS: [(&str, &str, u32); 2] = [
    ("native-sequence-operators", "SequenceAppendTypeError", 2182),
    ("native-temporal-operators", "NativeLenTypeError", 2283),
];

fn corpus(name: &str) -> PathBuf {
    root().join(format!(
        "conformance/corpus/fairness-primary/specifications/{name}/{name}.tla"
    ))
}

fn fairness_copies(name: &str) -> [PathBuf; 2] {
    [
        root().join(format!(
            "crates/dive-api/tests/fixtures/fairness-primary/{name}.tla"
        )),
        corpus(name),
    ]
}

fn type_error_copies(suite: &str, name: &str) -> [PathBuf; 2] {
    [
        root().join(format!(
            "crates/dive-api/tests/fixtures/{suite}/models/{name}/{name}.tla"
        )),
        root().join(format!(
            "crates/dive-liveness/tests/fixtures/probes/{suite}/models/{name}/{name}.tla"
        )),
    ]
}

fn request(file: &Path, tlc: bool, workers: usize) -> CheckRequest {
    CheckRequest {
        file: file.to_owned(),
        config: Some(file.with_extension("cfg")),
        compat_tlc: tlc,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    }
}

/// Every field of the result a user or the harness compares.
fn observed(file: &Path, tlc: bool, workers: usize) -> Value {
    let report = check_file(&request(file, tlc, workers)).expect("check");
    let json = report.to_json();
    json!({
        "verdict": json["verdict"],
        "exit_code": report.exit_code_for(ExitConvention::Tlc),
        "native_exit_code": report.exit_code_for(ExitConvention::Native),
        "tlc": json["tlc"],
        "error_site": json["error_site"],
        "property": json["property"],
        "statistics": json["statistics"],
        "diagnostic": json["diagnostics"][0]["code"],
        "message": json["message"],
        "trace": json["counterexample"]["trace"],
        "validation": json["counterexample"]["validation"],
    })
}

fn same_at(file: &Path, tlc: bool, widths: &[usize]) -> Value {
    let one = observed(file, tlc, 1);
    for &workers in widths {
        assert_eq!(
            observed(file, tlc, workers),
            one,
            "{} compat_tlc={tlc} workers={workers}",
            file.display()
        );
    }
    one
}

fn assert_general_1000(one: &Value, file: &Path) {
    assert_eq!(one["verdict"], "evaluation-error", "{}", file.display());
    assert_eq!(one["exit_code"], 255);
    assert_eq!(one["tlc"]["code"], 1000);
    assert_eq!(one["error_site"], "temporal-source-row");
    assert_eq!(one["validation"], "valid");
}

/// `--compat=tlc` refuses such an error. The default profile reports it when it
/// labels the state (#3053).
fn assert_row_error(one: &Value, file: &Path, tlc: bool, code: u32) {
    if tlc {
        return assert_refusal(one, file);
    }
    assert_eq!(one["verdict"], "evaluation-error", "{}", file.display());
    assert_eq!(one["exit_code"], 255, "{one}");
    assert_eq!(one["tlc"]["code"], code, "{one}");
    assert_eq!(one["error_site"], "temporal-state", "{one}");
    assert_eq!(one["validation"], "valid", "{one}");
}

fn assert_refusal(one: &Value, file: &Path) {
    assert_eq!(one["verdict"], "unsupported", "{}", file.display());
    assert_eq!(one["exit_code"], 3);
    assert!(one["tlc"].is_null());
}

/// The default profile's result for a `Next` error that TLC may put behind a
/// temporal one (D-053). It is refused where the property has no value on an
/// initial state or is not a formula TLC accepts; the result is then `true`.
/// Otherwise it is reported with a confirmed word that claims no TLC class.
fn next_refused(one: &Value, file: &Path, context: &str) -> bool {
    if one["verdict"] == "unsupported" {
        assert_refusal(one, file);
        return true;
    }
    assert_eq!(one["verdict"], "evaluation-error", "{context}: {one}");
    // A constant part without a Boolean value ends the check before Init.
    if one["error_site"].is_null() {
        assert!(one["trace"].is_null(), "{context}: {one}");
        assert_eq!(one["exit_code"], 255, "{context}: {one}");
        return true;
    }
    assert_eq!(one["error_site"], "next-state", "{context}: {one}");
    assert_eq!(one["tlc"]["verified"], false, "{context}: {one}");
    assert_eq!(one["validation"], "valid", "{context}: {one}");
    assert_eq!(validation(file, false, &one["trace"]), "valid", "{context}");
    false
}

/// The `Next` error TLC reports whatever the fairness row does, with a word
/// the independent validator confirms under the temporal configuration.
fn assert_next_error(one: &Value, file: &Path, tlc: bool, verdict: &str, code: u32, exit: i32) {
    assert_eq!(one["verdict"], verdict, "{}", file.display());
    assert_eq!(one["exit_code"], exit);
    assert_eq!(one["tlc"]["code"], code);
    assert_eq!(one["error_site"], "next-state");
    assert_eq!(
        one["statistics"]["generated"], 1,
        "TLC's golden counts: 1 generated, 1 distinct, depth 1"
    );
    assert_eq!(one["statistics"]["distinct"], 1);
    assert_eq!(one["statistics"]["depth"], 1);
    assert_eq!(validation(file, tlc, &one["trace"]), "valid");
}

fn validation(file: &Path, tlc: bool, word: &Value) -> String {
    let model = SpecModel::load(
        file,
        &file.with_extension("cfg"),
        &TraceOptions {
            compat_tlc: tlc,
            run: Some((0, 0)),
            ..TraceOptions::default()
        },
    )
    .expect("fresh source model");
    let word = dive_trace::TraceDoc::from_json(word).expect("trace document");
    match model.try_validate(&word).expect("fresh replay").validation {
        dive_trace::Validation::Valid => "valid".into(),
        dive_trace::Validation::Unsupported(reason) => format!("unsupported: {reason}"),
        other => format!("{other:?}"),
    }
}

#[test]
fn a_first_state_error_has_one_class_and_exit_code_at_one_and_four_workers() {
    // A failing Next, a completed Next before a failing fairness row, a row
    // error with no certified class, and a Next error TLC reports itself.
    for name in ["MinChooseFair", "MinChooseFairSafeNext"] {
        let [file, _] = fairness_copies(name);
        assert_general_1000(&same_at(&file, false, &[4]), &file);
    }
    let [file, _] = type_error_copies("native-temporal-operators", "NativeLenTypeError");
    assert_row_error(&same_at(&file, false, &[4]), &file, false, 2283);
    let file = corpus("RowDifferentPrimary");
    let one = same_at(&file, false, &[4]);
    assert_next_error(&one, &file, false, "evaluation-error", 2179, 255);
}

#[test]
fn every_first_state_error_fixture_agrees_across_worker_counts_in_both_profiles() {
    for tlc in [false, true] {
        for name in SOURCE_ROW_ERRORS {
            for file in fairness_copies(name) {
                assert_general_1000(&same_at(&file, tlc, &WIDTHS), &file);
            }
        }
        for (suite, name, code) in UNCERTIFIED_ROW_ERRORS {
            for file in type_error_copies(suite, name) {
                assert_row_error(&same_at(&file, tlc, &WIDTHS), &file, tlc, code);
            }
        }
        // Next fails with a division by zero; the fairness row fails with a
        // CHOOSE (RowDifferentPrimary) or with the same division (DivRow).
        for file in fairness_copies("RowDifferentPrimary")
            .into_iter()
            .chain([corpus("DivRow")])
        {
            let one = same_at(&file, tlc, &WIDTHS);
            assert_next_error(&one, &file, tlc, "evaluation-error", 2179, 255);
        }
        let file = corpus("AssertNext");
        let one = same_at(&file, tlc, &WIDTHS);
        assert_next_error(&one, &file, tlc, "assertion-failure", 2132, 14);
    }
}

#[test]
#[allow(clippy::too_many_lines, reason = "one table of property shapes")]
fn a_next_error_behind_a_failing_property_predicate_of_the_initial_state() {
    // TLC evaluates the tableau's state predicates on the initial state before
    // Next, so the Next error is not what TLC reports. `[]<>p` and `<>[]p` are
    // split off the tableau: TLC evaluates their `p` only after Next (pinned
    // TLC reports 2179 for both recurrence shapes and 1000 for `<>p`).
    let scratch = std::env::temp_dir().join(format!("dive-first-source-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("temporary source directory");
    let file = scratch.join("InitAtom.tla");
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nPROPERTY Live\n",
    )
    .expect("configuration");
    let write = |live: &str| {
        std::fs::write(
            &file,
            format!(
                "---- MODULE InitAtom ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 \\div x\nSpec == Init /\\ [][Next]_x\nFairDef == WF_x(Next)\nLive == {live}\n====\n"
            ),
        )
        .expect("source");
    };
    for tlc in [false, true] {
        let mut word = Value::Null;
        let mut refused = Vec::new();
        for live in [
            "<>(x = 1)",
            "[]<>((1 \\div x) = 1)",
            "<>[]((1 \\div x) = 1)",
            "[]<>((1 \\div x) = 1) => <>(x = 1)",
            "[]([]<>((1 \\div x) = 1))",
            "FALSE ~> (x + 1)",
            "TRUE ~> (x + 1)",
            "TRUE ~> ((1 \\div x) = 1)",
            "[](WF_x(Next))",
            "[](WF_<<1 \\div x>>(Next))",
            "[](FairDef)",
        ] {
            write(live);
            let one = same_at(&file, tlc, &WIDTHS);
            assert_eq!(one["tlc"]["code"], 2179, "{live}: {one}");
            assert_eq!(validation(&file, tlc, &one["trace"]), "valid", "{live}");
            // The claimed class is checked, not trusted.
            let mut forged = one["trace"].clone();
            forged["ending"]["ec"] = json!("TLC_MODULE_EVALUATING");
            assert_ne!(validation(&file, tlc, &forged), "valid");
            word = one["trace"].clone();
        }
        // The `S` of `<>S` fails on the only initial state: TLC's GENERAL
        // 1000 (#1716), never the Next error.
        write("<>((1 \\div x) = 1)");
        let one = same_at(&file, tlc, &WIDTHS);
        assert_eq!(one["verdict"], "evaluation-error", "{one}");
        assert_eq!(one["tlc"]["code"], 1000, "{one}");
        assert_eq!(one["error_site"], "temporal-initial-state", "{one}");
        assert!(validation(&file, tlc, &word).starts_with("unsupported"));
        for live in [
            "((1 \\div x) = 1) ~> (x = 1)",
            "<>([]<>((1 \\div x) = 1))",
            // Shapes TLC rejects before it computes a state.
            "<>(x = 5 /\\ 1 \\div 0 = 1)",
            "[]<>(1 \\div 0 = 1)",
            "[]<>(7)",
            "<>((x = 5) => (1 \\div 0 = 1))",
            "<>(IF x = 5 THEN 1 \\div 0 = 1 ELSE FALSE)",
        ] {
            write(live);
            let one = same_at(&file, tlc, &WIDTHS);
            // The default profile reports the Next error, whichever error
            // comes first in TLC's order (D-053).
            if tlc {
                assert_refusal(&one, &file);
            } else if next_refused(&one, &file, live) {
                refused.push(live);
            }
            // The ordered word is not valid for this property either.
            let result = validation(&file, tlc, &word);
            assert!(result.starts_with("unsupported"), "{live}: {result}");
        }
        // TLC rejects these at startup (2213, 2214), as --compat=tlc reports;
        // the default profile checks `<=>` and `<><<A>>_v` with their TLA+
        // meaning (D-048) and refuses the others. Under --compat=tlc a word
        // claiming the Next error is never valid.
        for (live, code, canonical) in [
            ("([]<>(x + 1)) <=> <>(x = 5)", 2213, true),
            ("WF_x(Next) <=> <>(x = 5)", 2213, true),
            ("<><<Next>>_x", 2214, true),
            ("[](SF_x(Next))", 2214, false),
            ("[](WF_x(Next) \\/ <>(x = 5))", 2214, false),
        ] {
            write(live);
            let one = same_at(&file, tlc, &WIDTHS);
            let result = validation(&file, tlc, &word);
            if tlc {
                assert_eq!(one["verdict"], "model-error", "{live}: {one}");
                assert_eq!(one["tlc"]["code"], code, "{live}");
                assert_eq!(one["exit_code"], 255, "{live}");
                assert!(result.starts_with("unsupported"), "{live}: {result}");
            } else if canonical {
                assert_eq!(one["tlc"]["code"], 2179, "{live}: {one}");
                assert_eq!(validation(&file, tlc, &one["trace"]), "valid", "{live}");
            } else {
                if next_refused(&one, &file, live) {
                    refused.push(live);
                }
                assert!(result.starts_with("unsupported"), "{live}: {result}");
            }
        }
        if !tlc {
            assert_eq!(
                refused,
                [
                    // TLC rejects these at startup.
                    "<>(x = 5 /\\ 1 \\div 0 = 1)",
                    "[]<>(1 \\div 0 = 1)",
                    "[]<>(7)",
                    "<>((x = 5) => (1 \\div 0 = 1))",
                    "<>(IF x = 5 THEN 1 \\div 0 = 1 ELSE FALSE)",
                ]
            );
        }
    }
    std::fs::remove_dir_all(scratch).expect("remove temporary source inputs");
}

fn golden(name: &str) -> Value {
    serde_json::from_str(
        &std::fs::read_to_string(root().join(format!(
            "conformance/golden/tlc-2026.10.06.014338/fairness-primary/specifications/{name}/{name}.cfg.json"
        )))
        .expect("golden"),
    )
    .expect("golden JSON")
}

/// TLC evaluates a property's state predicates on every initial state before
/// Next on any of them, so their error (GENERAL 1000, or 2102 for a value that
/// is not a Boolean) is its primary and the Next error is never reached. dive
/// reports TLC's error where one `S` of a property `<>S` fails on one initial
/// state (#1716). Otherwise `--compat=tlc` refuses by name (#1467), and the
/// default profile reports the Next error with a confirmed word (D-053), at
/// every worker count.
#[test]
fn a_next_error_behind_a_failing_initial_tableau_predicate_is_the_same_at_every_worker_count() {
    for (name, code) in [
        ("RowBehindTableauError", 1000),
        ("TableauInitNextError", 1000),
        ("TwoInitTableauError", 1000),
        ("TableauNonBooleanNext", 2102),
        // TLC's error here is a temporal one on an earlier initial state.
        ("LaterInitSuccessorError", 2179),
        ("LaterInitFairnessError", 2179),
        ("LaterInitFiftyStates", 2179),
    ] {
        let file = corpus(name);
        let codes = &golden(name)["result"]["error_codes"];
        assert!(
            codes
                .as_array()
                .is_some_and(|codes| codes.iter().any(|found| *found == code)),
            "{name}: {codes}"
        );
        let expected = &golden(name)["result"];
        for tlc in [false, true] {
            let one = same_at(&file, tlc, &WIDTHS);
            if one["error_site"] == "temporal-initial-state" {
                assert_eq!(one["verdict"], "evaluation-error", "{name}: {one}");
                assert_eq!(one["tlc"]["code"], expected["verdict_code"], "{name}");
                assert_eq!(one["exit_code"], expected["exit_code"], "{name}");
                assert_eq!(
                    one["statistics"]["distinct"], expected["counts"]["distinct_states"],
                    "{name}"
                );
                assert_eq!(
                    one["statistics"]["generated"], expected["counts"]["states_generated"],
                    "{name}"
                );
                continue;
            }
            if !tlc {
                assert!(!next_refused(&one, &file, name), "{name}: {one}");
                continue;
            }
            assert_refusal(&one, &file);
            assert!(
                one["message"].as_str().is_some_and(|message| {
                    message.contains("state predicates of the temporal")
                        || message.contains("a temporal property's state predicate that fails")
                }),
                "{name}: {one}"
            );
        }
    }
}

/// Parts TLC does not evaluate before Next keep the Next error: quantified
/// fairness, a fairness subscript, and predicates that evaluate on each of
/// several initial states. Class, exit code and counts are the goldens', and
/// the validator confirms the word, at every worker count.
#[test]
fn a_next_error_on_an_initial_state_keeps_tlcs_result_when_no_tableau_predicate_fails() {
    for name in [
        "QuantifiedFairNext",
        "FairSubscriptNext",
        "TwoInitNext",
        "RepeatedInitNext",
        "ConstraintFirstInitNext",
    ] {
        let file = corpus(name);
        let golden = golden(name);
        let expected = &golden["result"];
        assert_eq!(expected["verdict_code"], 2179, "{name}");
        for tlc in [false, true] {
            let one = same_at(&file, tlc, &WIDTHS);
            assert_eq!(one["verdict"], "evaluation-error", "{name}: {one}");
            assert_eq!(one["tlc"]["code"], 2179, "{name}");
            assert_eq!(one["exit_code"], expected["exit_code"], "{name}");
            assert_eq!(one["error_site"], "next-state", "{name}");
            let counts = &expected["counts"];
            let statistics = &one["statistics"];
            assert_eq!(
                statistics["generated"], counts["states_generated"],
                "{name}"
            );
            assert_eq!(statistics["distinct"], counts["distinct_states"], "{name}");
            assert_eq!(
                statistics["left_on_queue"], counts["states_left_on_queue"],
                "{name}"
            );
            assert_eq!(statistics["depth"], counts["depth"], "{name}");
            let result = validation(&file, tlc, &one["trace"]);
            assert_eq!(result, "valid", "{name}");
            if name == "ConstraintFirstInitNext" {
                assert_eq!(one["trace"]["states"][0]["values"]["x"], 1);
                let mut outside = one["trace"].clone();
                outside["states"][0]["values"]["x"] = json!(0);
                assert_ne!(validation(&file, tlc, &outside), "valid");
            }
        }
    }
}

const LATER_NEXT: &str = "x' = IF x = 1 THEN 3 ELSE 1 \\div 0";
/// (Init, Next, fairness conjunct of Spec, Live) of the later-initial-state
/// shapes; `LATER_NEXT` fails on the second initial state.
const LATER_INIT_SHAPES: [(&str, &str, &str, &str); 23] = [
    ("x \\in {1, 2}", LATER_NEXT, "", "<>(1 \\div (x - 3) = 1)"),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        "",
        "<>(IF x = 3 THEN 7 ELSE FALSE)",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        "",
        "[]<><<x' = 1 \\div (x - 1)>>_x",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        " /\\ SF_x(x' = 1 \\div (x - 1) /\\ Next)",
        "<>(x = 5)",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        " /\\ WF_x(x' = 1 \\div (x - 1) /\\ Next)",
        "<>(x = 5)",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        "",
        "WF_<<1 \\div (x - 1)>>(Next)",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        " /\\ WF_<<1 \\div (x - 1)>>(Next)",
        "<>(x = 5)",
    ),
    ("x \\in {1, 2}", LATER_NEXT, "", "[]<>(1 \\div (x - 1) = 1)"),
    ("x \\in {1, 2}", LATER_NEXT, "", "<>[](1 \\div (x - 1) = 1)"),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        "",
        "[]<>(IF x = 1 THEN 7 ELSE FALSE)",
    ),
    ("x \\in {1, 2}", LATER_NEXT, "", "[]<>(1 \\div (x - 3) = 1)"),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        " /\\ \\A i \\in {1, 2} : WF_x(x' = i \\div (x - 1) /\\ Next)",
        "<>(x = 5)",
    ),
    ("x \\in {1, 2}", LATER_NEXT, " /\\ WF_x(Next)", "<>(x = 5)"),
    ("x \\in {1, 2}", LATER_NEXT, "", "[]<><<Next>>_x"),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        "",
        "(x = 1) ~> (1 \\div (x - 3) = 1)",
    ),
    (
        "x \\in {1, 2}",
        "x' = IF x = 2 THEN 1 \\div 0 ELSE IF x = 1 THEN 3 ELSE 4",
        "",
        "<>(1 \\div (x - 4) = 1)",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        " /\\ WF_x(x' = 1 \\div (x - 1))",
        "<>(x = 5)",
    ),
    (
        "x \\in {1, 2}",
        "x' = IF x = 1 THEN 1 ELSE 1 \\div 0",
        "",
        "<>(1 \\div (x - 3) = 1)",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        "",
        "<><<x' = 1 \\div (x - 1)>>_x",
    ),
    (
        "x \\in {1, 2}",
        LATER_NEXT,
        "",
        "[]<>(ENABLED (x' = 1 \\div (x - 1)))",
    ),
    ("x \\in {1, 2}", LATER_NEXT, "", "<>(x = 5)"),
    (
        "x \\in {0, 1}",
        "x' = IF x = 0 THEN 7 ELSE 1 \\div (x - 1)",
        "",
        "<>([i \\in 0..1 |-> FALSE][x])",
    ),
    (
        "x \\in 0..49",
        "x' = IF x = 49 THEN 1 \\div 0 ELSE x + 100",
        "",
        "<>(1 \\div (x - 120) = 1)",
    ),
];

/// With one worker TLC finishes an earlier initial state, every temporal
/// check on its row included, before it evaluates Next on a later one. dive
/// does not model those rows: `--compat=tlc` refuses a Next error on a later
/// initial state at every worker count, and a word that claims TLC's order is
/// never valid. The default profile reports the error with a word that claims
/// no order (D-053).
#[test]
fn a_next_error_on_a_later_initial_state_claims_no_order() {
    let scratch = std::env::temp_dir().join(format!("dive-later-init-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("temporary source directory");
    let file = scratch.join("LaterInit.tla");
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("configuration");
    let write = |init: &str, next: &str, fair: &str, live: &str| {
        std::fs::write(
            &file,
            format!(
                "---- MODULE LaterInit ----\nEXTENDS Naturals\nVARIABLE x\nNext == {next}\nInit == {init}\nSpec == Init /\\ [][Next]_x{fair}\nLive == {live}\n====\n"
            ),
        )
        .expect("source");
    };
    let mut refused = Vec::new();
    for (init, next, fair, live) in LATER_INIT_SHAPES {
        // The state on which Next fails, as the only initial state: an honest
        // word for the same Next expression at the same source position.
        let failing = match init {
            "x \\in {0, 1}" => "x = 1",
            "x \\in 0..49" => "x = 49",
            _ => "x = 2",
        };
        for tlc in [false, true] {
            write(failing, next, "", "<>(x = 5)");
            let honest = observed(&file, tlc, 1);
            assert_eq!(honest["tlc"]["code"], 2179, "{next}: {honest}");
            assert_eq!(validation(&file, tlc, &honest["trace"]), "valid");
            write(init, next, fair, live);
            let one = same_at(&file, tlc, &WIDTHS);
            if tlc && live.starts_with("<><<") {
                // TLC rejects `<><<A>>_v` at startup (2214).
                assert_eq!(one["tlc"]["code"], 2214, "{live}: {one}");
            } else if tlc {
                assert_refusal(&one, &file);
            } else if next_refused(&one, &file, live) {
                refused.push((fair, live));
            }
            let result = validation(&file, tlc, &honest["trace"]);
            assert!(result.starts_with("unsupported"), "{live}: {result}");
        }
    }
    assert_eq!(
        refused,
        [
            ("", "<>(IF x = 3 THEN 7 ELSE FALSE)"),
            ("", "[]<>(IF x = 1 THEN 7 ELSE FALSE)"),
        ]
    );
    std::fs::remove_dir_all(scratch).expect("remove temporary source inputs");
}

/// The validator enumerates Init again to find the first initial state. It
/// stops at a fixed number of states and answers `unsupported` beyond it.
#[test]
fn the_validator_bounds_its_initial_state_enumeration() {
    let scratch = std::env::temp_dir().join(format!("dive-init-bound-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("temporary source directory");
    let file = scratch.join("InitBound.tla");
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("configuration");
    let write = |init: &str| {
        std::fs::write(
            &file,
            format!(
                "---- MODULE InitBound ----\nEXTENDS Naturals\nVARIABLE x\nNext == x' = 1 \\div x\nInit == {init}\nSpec == Init /\\ [][Next]_x\nLive == <>(x = 5)\n====\n"
            ),
        )
        .expect("source");
    };
    write("x = 0");
    let honest = observed(&file, false, 1);
    assert_eq!(validation(&file, false, &honest["trace"]), "valid");
    write("x \\in 0..10000000");
    let started = std::time::Instant::now();
    let result = validation(&file, false, &honest["trace"]);
    assert!(result.starts_with("unsupported"), "{result}");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(30),
        "{:?}",
        started.elapsed()
    );
    std::fs::remove_dir_all(scratch).expect("remove temporary source inputs");
}
