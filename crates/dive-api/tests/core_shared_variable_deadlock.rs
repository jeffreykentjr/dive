//! A deadlock in a behavior whose instance puts one variable for two (#2809).
//!
//! With `p <- a, q <- a`, a step gives `p'` and `q'` one value. The trace
//! check looks for a step of the root module's variables; `ENABLED` would
//! take `p'` and `q'` as two unknowns (D-081).
#![allow(clippy::expect_used, reason = "fixed test specifications")]

use dive_api::ExitConvention;
use dive_api::trace::{Ending, SpecModel, TraceDoc, TraceOptions, Validation};
use dive_runtime::CheckOptions;
use serde_json::json;

use crate::core_final;

const CONFIG: &str = "SPECIFICATION Spec\n";

/// An instance with the next-state relation `next` under `with`.
fn module(next: &str, with: &str) -> String {
    format!(
        "---- MODULE Case ----\nEXTENDS Integers\nVARIABLE a\n\
         ---- MODULE Inner ----\nVARIABLES p, q\nStart == p = 0 /\\ q = 0\nNext == {next}\n\
         Spec == Start /\\ [][Next]_<<p, q>>\n====\n\
         I == INSTANCE Inner WITH {with}\n\
         Spec == I!Spec\n====\n"
    )
}

/// The exit under TLC's convention and the length of the counterexample.
fn check(source: &str) -> (u8, usize, String) {
    let report = core_final::run(source, CONFIG, &CheckOptions::dive(0));
    let doc = report.to_json();
    (
        report.exit_code_for(ExitConvention::Tlc),
        doc["counterexample"]["trace"]["states"]
            .as_array()
            .map_or(0, Vec::len),
        doc["message"].as_str().unwrap_or_default().to_owned(),
    )
}

#[test]
fn a_step_that_gives_one_variable_two_values_is_a_deadlock() {
    for with in ["p <- a, q <- a", "p <- a, q <- a + 0"] {
        for (next, states) in [
            ("p' = 1 /\\ q' = 2", 1),
            ("p' = 1 /\\ q' = q", 1),
            ("\\E v \\in 1..2 : p' = v /\\ q' = 3 - v", 1),
            ("p < 2 /\\ p' = p + 1 /\\ q' = q + 1", 3),
            ("p' = p + 1 /\\ q' = 1", 2),
        ] {
            let (exit, length, message) = check(&module(next, with));
            assert_eq!((exit, length), (11, states), "{next}, {with}: {message}");
        }
    }
    let (exit, _, message) = check(&module("p' = 1 /\\ UNCHANGED q", "p <- a, q <- a"));
    assert_eq!(exit, 11, "{message}");
}

#[test]
fn a_step_that_gives_one_variable_one_value_is_none() {
    for next in ["p' = 1 /\\ q' = 1", "p' \\in 0..1 /\\ q' \\in 1..2"] {
        let (exit, _, message) = check(&module(next, "p <- a, q <- a"));
        assert_eq!(exit, 0, "{next}: {message}");
    }
}

#[test]
fn a_claimed_deadlock_with_a_step_is_refuted() {
    let doc = TraceDoc::behavior(vec![json!({"a": 0})])
        .expect("document")
        .with_ending(Ending::Deadlock);
    for compat_tlc in [false, true] {
        let options = TraceOptions {
            compat_tlc,
            ..TraceOptions::default()
        };
        let read = |next: &str| {
            SpecModel::from_source(
                "Case.tla",
                &module(next, "p <- a, q <- a"),
                CONFIG,
                &options,
            )
            .expect("model")
            .validate(&doc)
            .validation
        };
        assert_eq!(read("p' = 1 /\\ q' = 2"), Validation::Valid);
        for next in ["p' = 1 /\\ q' = 1", "p' \\in 0..1 /\\ q' \\in 1..2"] {
            assert!(
                matches!(read(next), Validation::Invalid(why) if why.detail.contains("has a successor")),
                "{next}"
            );
        }
    }
}
