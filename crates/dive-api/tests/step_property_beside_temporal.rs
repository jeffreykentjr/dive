//! A step property `[][A]_v` beside a temporal one is checked on the steps the
//! search generates: a state with no step out closes with a stutter, where
//! `[A]_v` holds whatever `A` is. An `A` without a value on a real step is an
//! error.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use crate::core_final::{self, Files};

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{ExitConvention, SimulateRequest};
use dive_runtime::CheckOptions;
use serde_json::Value;

/// `x` counts from 0 to 2 and stops there.
fn source(live: &str, act: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n\
         Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
         Live == {live}\nAct == {act}\n====\n"
    )
}

const CFG: &str = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY Live\nPROPERTY Act\n";

/// `Act` has no value where `x = 2`, which no step leaves.
const LAST: &str = "[][1 \\div (2 - x) < 5]_x";

/// The reports of both profiles, with TLC's exit code checked.
fn check(live: &str, act: &str, exit: u8) -> [(Value, bool); 2] {
    [
        (CheckOptions::dive(0), false),
        (CheckOptions::tlc(0, 0), true),
    ]
    .map(|(options, tlc)| {
        let report = core_final::run(&source(live, act), CFG, &options);
        let json = report.to_json();
        let at = format!("tlc={tlc} {live} {act}: {json}");
        assert_eq!(report.exit_code_for(ExitConvention::Tlc), exit, "{at}");
        (json, tlc)
    })
}

#[test]
fn a_step_property_is_not_evaluated_on_the_last_stutter() {
    for act in [LAST, "[][x' > x]_x /\\ [][1 \\div (2 - x) < 5]_x"] {
        for live in ["<>(x = 2)", "[]<>(x = 2)", "x = 0 ~> x = 2"] {
            check(live, act, 0);
        }
        // The word of a false property ends in the same stutter.
        for (json, _) in check("<>(x = 3)", act, 13) {
            assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
            assert_eq!(
                json["counterexample"]["trace"]["properties"],
                serde_json::json!(["Live"]),
                "{json}"
            );
        }
    }
    // The subscript may have no value there either.
    let subscript = "[][x' > x]_(IF x = 2 THEN 1 \\div 0 ELSE x)";
    check("<>(x = 2)", subscript, 0);
    // In one property too.
    check("<>(x = 2) /\\ [][1 \\div (2 - x) < 5]_x", "[][x' > x]_x", 0);
    check(
        "<>(x = 3) /\\ [][1 \\div (2 - x) < 5]_x",
        "[][x' > x]_x",
        13,
    );
}

#[test]
fn a_false_step_property_still_fails() {
    for live in ["<>(x = 2)", "<>(x = 3)"] {
        for (json, _) in check(live, "[][1 \\div (2 - x) < 1]_x", 13) {
            assert_eq!(json["property"], "Act", "{json}");
            assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
        }
    }
}

/// TLC: "Evaluating action property Act failed", with the exit code of the
/// error. Under `--compat=tlc` an error after the first step is reported only
/// when no other can come first (D-053).
#[test]
fn an_error_on_a_real_step_is_reported() {
    for live in ["<>(x = 2)", "<>(x = 3)"] {
        for (act, states, exit) in [
            ("[][1 \\div x < 5]_x", 2, 255),
            ("[][1 \\div (1 - x) < 5]_x", 3, 255),
            ("[][1 \\div (2 - x') < 5]_x", 3, 255),
            ("[][IF x = 0 THEN 7 ELSE TRUE]_x", 2, 75),
            ("[][IF x = 1 THEN 7 ELSE TRUE]_x", 3, 75),
        ] {
            for compat_tlc in [false, true] {
                let options = if compat_tlc {
                    CheckOptions::tlc(0, 0)
                } else {
                    CheckOptions::dive(0)
                };
                let report = core_final::run(&source(live, act), CFG, &options);
                let json = report.to_json();
                let code = report.exit_code_for(ExitConvention::Tlc);
                if compat_tlc && states == 3 && json["verdict"] == "unsupported" {
                    assert!(
                        json.to_string().contains("a later Next error where"),
                        "{json}"
                    );
                    continue;
                }
                assert_eq!(code, exit, "tlc={compat_tlc} {live} {act}: {json}");
                assert_eq!(json["verdict"], "evaluation-error", "{json}");
                assert_eq!(json["error_site"], "implied-action", "{json}");
                let word = &json["counterexample"];
                assert_eq!(word["validation"], "valid", "{json}");
                assert_forgeries_fail(live, act, compat_tlc, &word["trace"], states);
            }
        }
    }
}

/// The word is valid as reported; without its first state, or with its last
/// step replaced by one on which `Act` has a value, it is not.
fn assert_forgeries_fail(live: &str, act: &str, compat_tlc: bool, word: &Value, states: usize) {
    let files = Files::new(&source(live, act), CFG);
    let options = TraceOptions {
        compat_tlc,
        run: Some((0, 0)),
        ..TraceOptions::default()
    };
    let config = files.file.with_extension("cfg");
    let model = SpecModel::load(&files.file, &config, &options).expect("model");
    let trace = TraceDoc::from_json(word).expect("trace");
    assert_eq!(trace.states.len(), states, "{word}");
    let validate = |trace: &TraceDoc| {
        let report = model.try_validate(trace).expect("a validation");
        report.validation
    };
    assert_eq!(validate(&trace), Validation::Valid);
    let mut shifted = trace.clone();
    shifted.states.remove(0);
    shifted.labels.remove(0);
    shifted.length = Some(shifted.states.len());
    let mut stuttering = trace;
    let last = stuttering.states.len() - 1;
    let source = stuttering.states[last - 1].clone();
    stuttering.states[last] = source;
    for forged in [shifted, stuttering] {
        let validation = validate(&forged);
        assert_ne!(validation, Validation::Valid, "{act}: {forged:?}");
    }
}

#[test]
fn simulation_agrees() {
    for (live, act, violated) in [
        ("<>(x = 2)", LAST, false),
        ("<>(x = 3)", LAST, true),
        ("<>(x = 2)", "[][1 \\div (2 - x) < 1]_x", true),
    ] {
        let files = Files::new(&source(live, act), CFG);
        for compat_tlc in [false, true] {
            let mut request = SimulateRequest::default();
            request.file.clone_from(&files.file);
            request.compat_tlc = compat_tlc;
            request.seed = Some(7);
            request.traces = 3;
            request.depth = Some(6);
            let json = dive_api::simulate_file(&request)
                .expect("a simulation report")
                .to_json();
            assert_ne!(json["result"], "unsupported", "{live} {act}: {json}");
            assert_eq!(
                json["violation_validated"], violated,
                "{live} {act}: {json}"
            );
        }
    }
}
