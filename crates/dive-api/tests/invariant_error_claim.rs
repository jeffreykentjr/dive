//! An invariant that cannot be evaluated is reported for every kind of state
//! value and any number of states: the trace's steps are valid and the
//! invariant raises the error in its last state (#2940).
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::Value;

/// Checks `n` counting up from 0 beside a variable that keeps `value`.
fn run(tag: &str, value: &str, inv: &str, compat_tlc: bool, workers: usize) -> (i32, Value) {
    let dir = std::env::temp_dir().join(format!("dive-inv-claim-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(
        &file,
        format!(
            r"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
CONSTANTS P, a
VARIABLES n, s
Init == n = 0 /\ s = {value}
Next == n < 400 /\ n' = n + 1 /\ s' = s
Inv == {inv}
===="
        ),
    )
    .expect("module");
    let config = file.with_extension("cfg");
    std::fs::write(
        &config,
        "CONSTANTS a = a\n P = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    let request = CheckRequest {
        config: Some(config),
        file,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    (
        report.exit_code_for(ExitConvention::Tlc).into(),
        report.to_json(),
    )
}

/// The error of `inv` at `n = at` ends the run with its trace.
fn reported(tag: &str, value: &str, wrong: &str, at: usize) {
    for compat in [false, true] {
        for workers in [1, 4] {
            let tag = format!("{tag}{compat}{workers}");
            let inv = format!("n = {at} => {wrong}");
            let (exit, json) = run(&tag, value, &inv, compat, workers);
            let context = format!("{value} {inv} {compat} {workers}: {json}");
            assert_eq!(exit, 76, "{context}");
            assert_eq!(json["verdict"], "evaluation-error", "{context}");
            assert_eq!(json["error_site"], "invariant", "{context}");
            let word = &json["counterexample"];
            assert_eq!(word["length"], at + 1, "{context}");
            assert_eq!(word["validation"], "valid", "{context}");
        }
    }
}

#[test]
fn an_invariant_error_is_reported_for_every_kind_of_value() {
    for (i, value) in [
        "{1}",
        "{a}",
        r#"{"u"}"#,
        "{{a}}",
        "{[k |-> a]}",
        r"[p \in P |-> {p}]",
        r"{[p \in P |-> 0]}",
        "<<[k |-> {a}]>>",
        "SUBSET P",
    ]
    .into_iter()
    .enumerate()
    {
        for (k, wrong) in [
            r"1 \div 0 = 1",
            r"[i \in {1} |-> 1][n + 1] = 1",
            r#"Assert(FALSE, "no")"#,
        ]
        .into_iter()
        .enumerate()
        {
            reported(&format!("kind{i}-{k}"), value, wrong, 1);
        }
    }
}

#[test]
fn an_invariant_error_is_reported_after_any_number_of_states() {
    for at in [63, 64, 300] {
        for (i, value) in ["0", "{a}"].into_iter().enumerate() {
            reported(&format!("size{at}-{i}"), value, r"1 \div 0 = 1", at);
        }
    }
}

/// TLC's class is claimed only where the ordered replay proves it (D-061).
#[test]
fn the_class_is_verified_only_where_its_replay_proves_it() {
    for (tag, value, at, verified) in [
        ("a", "0", 1, true),
        ("b", "{a}", 1, false),
        ("c", "0", 64, false),
    ] {
        let inv = format!(r"n = {at} => 1 \div 0 = 1");
        let (_, json) = run(&format!("class{tag}"), value, &inv, false, 1);
        assert_eq!(json["tlc"]["code"], 2111, "{json}");
        assert_eq!(json["tlc"]["verified"], verified, "{json}");
    }
}
