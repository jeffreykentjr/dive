//! Replay integer witnesses without the solver, including forged words.
#![allow(clippy::expect_used, reason = "fixed test models and trace fixtures")]

use dive_model::BindOptions;
use dive_trace::{Check, Ending, TraceDoc, Validation, validate_doc};
use serde_json::json;
use std::sync::Arc;

fn replay(step: &str, inv: &str, values: &[i64], ending: Ending) -> Validation {
    let spec = format!(
        r"---- MODULE IntegersReplay ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == {step}
Inv == {inv}
===="
    );
    let analyzed =
        dive_sema::analyze_source("IntegersReplay.tla", &spec, &dive_sema::Options::default());
    assert!(analyzed.accepted(), "{:?}", analyzed.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analyzed).expect("IR"));
    let cfg = dive_config::parse("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .into_config()
        .expect("config");
    let model = dive_model::bind(ir, &cfg, &BindOptions::dive()).expect("bound");
    let doc = TraceDoc::behavior(values.iter().map(|x| json!({"x":x})).collect())
        .expect("state rows")
        .with_ending(ending);
    validate_doc(&model, &doc, &[]).0.validation
}

#[test]
fn transition_requires_a_witness_for_the_actual_target() {
    let step = r"\E n \in Nat : n > x /\ x'=n";
    let check = |x| replay(step, "x=0", &[0, x], Ending::Invariant("Inv".into()));
    assert_eq!(check(123_456), Validation::Valid);
    assert!(matches!(check(-1), Validation::Invalid(f) if f.check==Check::Next));
    assert!(matches!(check(0), Validation::Invalid(f) if f.check==Check::Next));
}

#[test]
fn deadlock_needs_the_whole_guard_to_be_unsatisfiable() {
    let check = |step| replay(step, "TRUE", &[0], Ending::Deadlock);
    assert_eq!(check(r"\E n \in Nat : n+1=x /\ x'=n"), Validation::Valid);
    for step in [
        r"\E n \in Int : n+1=x /\ x'=n",
        r"\E n \in Nat : n > 123456 /\ x'=n",
        r"\E n \in Int : 3*n < -5 /\ 3*n >= -6 /\ x'=n",
    ] {
        assert!(
            matches!(check(step), Validation::Invalid(f) if f.check==Check::Ending),
            "{step}"
        );
    }
    for step in [
        r"\E n \in Nat : n < 0",
        r"\E n \in Int : n*n= -1 /\ x'=n",
        r"\E n \in Nat : n<0 /\ x'=n+1",
    ] {
        assert!(!check(step).is_valid(), "{step}");
    }
}

#[test]
fn false_property_needs_an_integer_proof() {
    let check = |pred| replay("x'=x", pred, &[0], Ending::Invariant("Inv".into()));
    for pred in [
        r"\E n \in Int : 2*n = 3",
        r"\E n \in Nat : n+x < 0",
        r"\A n \in Int : n /= -90000",
        r"\A n \in Nat : 2*n =< 1234567",
        r"\E n \in Int : -2*n > 2 /\ -2*n < 4",
    ] {
        assert_eq!(check(pred), Validation::Valid, "{pred}");
    }
    for pred in [
        r"\A n \in Nat : n >= 0",
        r"\E n \in Int : -2*n >= 2 /\ -2*n < 4",
        r"\E n \in Int : n+x < 0",
        r"\A n \in Int : n*n < 0",
    ] {
        assert!(!check(pred).is_valid(), "{pred}");
    }
}
