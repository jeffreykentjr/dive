//! `dive check` replays each finite Core counterexample in the independent
//! validator and reports what it found.
#![allow(clippy::expect_used, reason = "test assertions")]

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use dive_api::{CheckReport, CheckRequest, ExitConvention, check_file};

fn check(body: &str, config: &str, compat_tlc: bool, workers: usize) -> CheckReport {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let directory: PathBuf = std::env::temp_dir().join(format!(
        "dive-counterexample-replay-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&directory).expect("directory");
    let file = directory.join("M.tla");
    let source = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, y\n{body}\n====\n"
    );
    std::fs::write(&file, source).expect("module");
    std::fs::write(
        file.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{config}\n"),
    )
    .expect("configuration");
    let report = check_file(&CheckRequest {
        file,
        compat_tlc,
        seed: Some(0),
        fp: Some(0),
        workers: Some(workers),
        ..CheckRequest::default()
    })
    .expect("check");
    let _ = std::fs::remove_dir_all(&directory);
    report
}

#[test]
fn violations_and_deadlocks_are_validated() {
    let init = "Init == x = 0 /\\ y = 0\n";
    for (body, config, exit) in [
        (
            "Next == x' = x + 1 /\\ y' = y\nInv == x < 3",
            "INVARIANT Inv",
            12,
        ),
        ("Next == x < 3 /\\ x' = x + 1 /\\ y' = y", "", 11),
        (
            "Next == x' = 1 - x /\\ y' = y\nProp == [][x' > x]_x",
            "PROPERTY Prop",
            13,
        ),
        // The error ends the trace; the last state's CONSTRAINT raises it.
        (
            "Next == x' = x + 1 /\\ y' = y\nLimit == x # 2 \\/ <<1, 2>>[x + 1] = 1",
            "CONSTRAINT Limit",
            75,
        ),
    ] {
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let report = check(&format!("{init}{body}"), config, compat_tlc, workers);
                let json = report.to_json();
                assert_eq!(report.exit_code_for(ExitConvention::Tlc), exit, "{json}");
                assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
                assert!(
                    json["counterexample"].get("validation_reason").is_none(),
                    "{json}"
                );
                assert!(
                    !report
                        .render_human()
                        .contains("not independently validated"),
                    "{json}"
                );
            }
        }
    }
}

/// TLC's test model Github743, whose disjuncts assign values of two types.
#[test]
fn a_step_between_types_is_validated() {
    let body = "Init == x = \"foo\" /\\ y = 0\n\
                Next == \\/ /\\ x' = \"foo\" /\\ y' = y + 1\n\
                \x20       \\/ /\\ x' = TRUE /\\ y' = y + 2\n\
                Inv == y < 5";
    for compat_tlc in [false, true] {
        let report = check(body, "INVARIANT Inv\nCHECK_DEADLOCK FALSE", compat_tlc, 1);
        let json = report.to_json();
        assert_eq!(report.exit_code_for(ExitConvention::Tlc), 12, "{json}");
        assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
    }
}

/// TLA+ leaves open whether `TRUE` is `1` or one of the functions, and the
/// validator does not try that many readings. Core refuses the set in the TLC
/// profile.
#[test]
fn an_undecided_counterexample_keeps_the_verdict_and_says_why() {
    let body = "Init == x = 0 /\\ y = 0\n\
                Next == x' = 1 - x /\\ y' = y\n\
                Inv == ([{\"a\", \"b\"} -> 1..3] \\cup {x, TRUE}) \\subseteq [{\"a\", \"b\"} -> 1..2] \\/ x = 0";
    let report = check(body, "INVARIANT Inv", false, 1);
    let json = report.to_json();
    let counterexample = &json["counterexample"];
    assert_eq!(json["verdict"], "invariant-violation", "{json}");
    assert_eq!(counterexample["validation"], "undecided", "{json}");
    let reason = counterexample["validation_reason"]
        .as_str()
        .expect("reason");
    let note = format!("The counterexample was not independently validated: {reason}");
    assert!(
        json["notes"]
            .as_array()
            .expect("notes")
            .iter()
            .any(|entry| entry == note.as_str()),
        "{json}"
    );
    assert!(report.render_human().contains(&note), "{json}");
}

/// The error follows a successor of the same state (corpus model
/// `DisjunctBeforeAssign`): the trace claims the error, not that it comes
/// first.
#[test]
fn an_error_after_a_successor_of_the_same_state_is_validated() {
    let body = "Init == x = <<>> /\\ y = 0\n\
                Next == (x = <<>> \\/ Head(x) = 1) /\\ x' = x /\\ y' = y";
    for compat_tlc in [false, true] {
        let json = check(body, "", compat_tlc, 1).to_json();
        assert_eq!(json["verdict"], "evaluation-error", "{json}");
        assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
        assert_eq!(json["counterexample"]["trace"]["version"], 11, "{json}");
    }
}

/// `C <- D` evaluates `D`'s body at every use, so a definition that reads the
/// level has another value in the search than at start-up (#2566). The
/// validator's successor generator must read it as its step check does.
#[test]
fn a_constant_that_reads_the_level_is_validated() {
    let step = "Next == C /\\ x' = (x + 1) % 3 /\\ y' = y";
    let level = "TLCGet(\"level\")";
    for (definitions, next, config, exit) in [
        (
            format!("D == {level} > 0\nInv == x < 2"),
            step,
            "INVARIANT Inv",
            12,
        ),
        (
            format!("E == {level} > 0\nD == E\nInv == x < 2"),
            step,
            "INVARIANT Inv",
            12,
        ),
        (
            format!("D == {level} < 2\nInv == x < 1"),
            step,
            "INVARIANT Inv",
            12,
        ),
        (format!("D == {level} < 2"), step, "", 11),
        (
            format!("D == {level}\nInv == x < 3"),
            "Next == x' = C /\\ y' = y",
            "INVARIANT Inv",
            12,
        ),
        (
            format!("D == {level} < 3\nInv == ENABLED (C /\\ x' = x /\\ y' = y)"),
            "Next == x' = (x + 1) % 3 /\\ y' = y",
            "INVARIANT Inv",
            12,
        ),
    ] {
        let body = format!("CONSTANT C\n{definitions}\nInit == x = 0 /\\ y = 0\n{next}");
        let config = format!("{config}\nCONSTANT C <- D");
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let report = check(&body, &config, compat_tlc, workers);
                let json = report.to_json();
                assert_eq!(
                    report.exit_code_for(ExitConvention::Tlc),
                    exit,
                    "{definitions}: {json}"
                );
                assert_eq!(
                    json["counterexample"]["validation"], "valid",
                    "{definitions}: {json}"
                );
            }
        }
    }
}
