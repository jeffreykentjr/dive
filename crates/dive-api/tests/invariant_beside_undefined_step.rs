//! An invariant beside a step property `[][A]_v` where `A` has no value on a
//! step that is taken: TLC reports "Evaluating action property Act failed".
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use crate::core_final::{self, Files};

use dive_api::ExitConvention;
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_runtime::CheckOptions;
use serde_json::Value;

/// `Act` has no value on the step from `x = 1`.
const ACT: &str = "[][1 \\div (1 - x) < 5]_x";
const UP: &str = "x < 3 /\\ x' = x + 1";
/// Every state but the first is generated again before `x = 1` is expanded.
const BACK: &str = "x < 3 /\\ x' \\in {0, x, x + 1}";

fn source(next: &str, invariant: &str, act: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANT N\nVARIABLE x\nInit == x = 0\n\
         Next == {next}\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == <>(x = 3)\n\
         TypeOK == {invariant}\nAct == {act}\n====\n"
    )
}

fn config(more: &str) -> String {
    format!(
        "CONSTANT N = 3\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\n\
         PROPERTY Act\n{more}"
    )
}

fn check(source: &str, config: &str, exit: u8, tlc: bool) -> Value {
    let options = if tlc {
        CheckOptions::tlc(0, 0)
    } else {
        CheckOptions::dive(0)
    };
    let report = core_final::run(source, config, &options);
    let json = report.to_json();
    let at = format!("tlc={tlc} {source} {config}: {json}");
    assert_eq!(report.exit_code_for(ExitConvention::Tlc), exit, "{at}");
    assert_eq!(json["counterexample"]["validation"], "valid", "{at}");
    json
}

#[test]
fn the_error_is_reported_when_the_invariant_holds() {
    for next in [UP, BACK] {
        for invariant in ["x \\in 0..3", "x \\in 0..N", "\\A i \\in 4..5 : x # i"] {
            for tlc in [false, true] {
                let json = check(&source(next, invariant, ACT), &config(""), 255, tlc);
                assert_eq!(json["verdict"], "evaluation-error", "{json}");
                assert_eq!(json["error_site"], "implied-action", "{json}");
            }
        }
        // An action that is no Boolean, and a temporal property beside them.
        let not_boolean = "[][IF x = 1 THEN 7 ELSE TRUE]_x";
        for tlc in [false, true] {
            check(
                &source(next, "x \\in 0..3", not_boolean),
                &config(""),
                75,
                tlc,
            );
        }
        check(
            &source(next, "x \\in 0..3", ACT),
            &config("PROPERTY Live\n"),
            255,
            false,
        );
    }
}

#[test]
fn a_false_invariant_comes_first() {
    // False before the error, and on the state its step generates.
    for (next, invariant) in [(UP, "x # 1"), (UP, "x # 2"), (BACK, "x # 1")] {
        for tlc in [false, true] {
            let json = check(&source(next, invariant, ACT), &config(""), 12, tlc);
            assert_eq!(json["property"], "TypeOK", "{json}");
        }
    }
    // The step from 1 back to 0 raises the error before 2 is generated.
    for tlc in [false, true] {
        check(&source(BACK, "x # 2", ACT), &config(""), 255, tlc);
    }
}

/// The word of the error does not validate for a model whose invariant is
/// false on the generated state, where TLC reports the invariant.
#[test]
fn the_error_is_not_confirmed_where_the_invariant_is_false() {
    for tlc in [false, true] {
        let json = check(&source(UP, "x \\in 0..3", ACT), &config(""), 255, tlc);
        let trace = TraceDoc::from_json(&json["counterexample"]["trace"]).expect("trace");
        for (invariant, valid) in [("x \\in 0..3", true), ("x # 2", false), ("x # 1", false)] {
            let files = Files::new(&source(UP, invariant, ACT), &config(""));
            let options = TraceOptions {
                compat_tlc: tlc,
                run: Some((0, 0)),
                ..TraceOptions::default()
            };
            let model = SpecModel::load(&files.file, &files.file.with_extension("cfg"), &options)
                .expect("model");
            let report = model.try_validate(&trace).expect("a validation");
            assert_eq!(
                report.validation == Validation::Valid,
                valid,
                "tlc={tlc} {invariant}: {:?}",
                report.validation
            );
        }
    }
}
