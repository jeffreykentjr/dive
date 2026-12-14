//! Temporal formulas TLC refuses at start-up (D-048): the default profile
//! checks them, `--compat=tlc` reports TLC's error. TLC's results are the
//! goldens of the `temporal-startup-shapes` corpus.
#![allow(clippy::expect_used, reason = "report regression assertions")]

use dive_api::{CheckRequest, check_file};
use std::path::{Path, PathBuf};

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/temporal-startup-shapes/specifications")
}

fn check(file: &Path, config: &Path, workers: usize, compat_tlc: bool) -> serde_json::Value {
    check_file(&CheckRequest {
        file: file.to_owned(),
        config: Some(config.to_owned()),
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    })
    .expect("finite check")
    .to_json()
}

fn shape(config: &str, workers: usize, compat_tlc: bool) -> serde_json::Value {
    let dir = corpus().join("TemporalShapes");
    check(
        &dir.join("TemporalShapes.tla"),
        &dir.join(format!("{config}.cfg")),
        workers,
        compat_tlc,
    )
}

const EQUIVALENCE: &str = "TLC cannot handle the temporal formula line ";
const ACTION: &str = "Temporal formulas containing actions must be of forms <>[]A or []<>A.";

fn assert_startup_error(report: &serde_json::Value, code: u64, name: &str, message: &str) {
    assert_eq!(report["verdict"], "model-error", "{report}");
    assert_eq!(report["tlc"]["code"], code, "{report}");
    assert_eq!(report["tlc"]["name"], name, "{report}");
    assert_eq!(report["tlc"]["exit_status"], 255, "{report}");
    assert!(
        report["message"]
            .as_str()
            .is_some_and(|text| text.starts_with(message)),
        "{report}"
    );
    assert!(report["statistics"].is_null(), "{report}");
}

#[test]
fn the_default_profile_checks_temporal_equivalence_and_eventual_actions() {
    for workers in [1, 4] {
        for config in [
            "IffTemporalHolds",
            "IffStateLeftHolds",
            "EventuallyActionHolds",
            "ActionThenEquivalence",
        ] {
            let report = shape(config, workers, false);
            assert_eq!(report["check_kind"], "temporal", "{config}: {report}");
            assert_eq!(report["verdict"], "success", "{config}: {report}");
            assert_eq!(report["statistics"]["distinct"], 2, "{config}: {report}");
            assert_eq!(report["statistics"]["generated"], 3, "{config}: {report}");
        }
        for config in [
            "IffTemporalFails",
            "IffStateRightFails",
            "EventuallyActionFails",
        ] {
            let report = shape(config, workers, false);
            assert_eq!(
                report["verdict"], "liveness-violation",
                "{config}: {report}"
            );
            assert_eq!(report["property"], config, "{report}");
            assert_eq!(
                report["counterexample"]["validation"], "valid",
                "{config}: {report}"
            );
        }
    }
}

#[test]
fn compat_reports_the_startup_error_of_tlc_at_every_width() {
    for workers in [1, 4] {
        for config in [
            "IffTemporalHolds",
            "IffTemporalFails",
            "IffStateLeftHolds",
            "IffStateRightFails",
            // TLC converts every formula before it classifies any, so the
            // equivalence listed second is reported.
            "ActionThenEquivalence",
        ] {
            let report = shape(config, workers, true);
            assert_startup_error(&report, 2213, "TLC_LIVE_CANNOT_HANDLE_FORMULA", EQUIVALENCE);
            assert!(
                report["message"]
                    .as_str()
                    .is_some_and(|text| text.ends_with(" of module TemporalShapes")),
                "{report}"
            );
        }
        for config in ["EventuallyActionHolds", "EventuallyActionFails"] {
            let report = shape(config, workers, true);
            assert_startup_error(&report, 2214, "TLC_LIVE_WRONG_FORMULA_FORMAT", ACTION);
        }
    }
    // The location is that of the whole equivalence, as TLC prints it.
    assert_eq!(
        shape("IffStateLeftHolds", 1, true)["message"],
        "TLC cannot handle the temporal formula line 17, col 22 to line 17, col 36 of module TemporalShapes"
    );
}

#[test]
fn compat_still_checks_the_shapes_tlc_accepts() {
    for workers in [1, 4] {
        for (config, verdict) in [
            ("ImpliesTemporalHolds", "success"),
            ("ImpliesStateRightFails", "liveness-violation"),
            ("NotTemporalFails", "liveness-violation"),
            ("NotNotTemporalHolds", "success"),
            ("AlwaysActionFails", "action-property-violation"),
            ("AlwaysEventuallyActionHolds", "success"),
            ("AlwaysEventuallyActionFails", "liveness-violation"),
            ("EventuallyAlwaysActionHolds", "success"),
            ("EventuallyAlwaysActionFails", "liveness-violation"),
        ] {
            for compat_tlc in [false, true] {
                let report = shape(config, workers, compat_tlc);
                assert_eq!(report["verdict"], verdict, "{config}: {report}");
            }
        }
    }
}

#[test]
fn compat_reports_the_startup_error_before_a_false_assume_or_a_failing_next() {
    let assume = corpus().join("FalseAssume");
    // TLC gave the same two errors for a Next that divides by zero on the
    // first state; the default profile reports that division (2179).
    let dir = std::env::temp_dir().join(format!("dive-startup-shapes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let failing = dir.join("FailingNext.tla");
    std::fs::write(
        &failing,
        "---- MODULE FailingNext ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 \\div 0\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nEquivalence == []<>(x = 0) <=> []<>(x = 1)\nEventuallyAction == <><<Next>>_x\n====\n",
    )
    .expect("module");
    for (property, code, name, message) in [
        (
            "Equivalence",
            2213,
            "TLC_LIVE_CANNOT_HANDLE_FORMULA",
            EQUIVALENCE,
        ),
        (
            "EventuallyAction",
            2214,
            "TLC_LIVE_WRONG_FORMULA_FORMAT",
            ACTION,
        ),
    ] {
        let config = dir.join(format!("{property}.cfg"));
        std::fs::write(
            &config,
            format!("SPECIFICATION Spec\nPROPERTY {property}\n"),
        )
        .expect("config");
        for workers in [1, 4] {
            let report = check(
                &assume.join("FalseAssume.tla"),
                &assume.join(format!("{property}.cfg")),
                workers,
                true,
            );
            assert_startup_error(&report, code, name, message);
            let report = check(&failing, &config, workers, true);
            assert_startup_error(&report, code, name, message);

            let report = check(
                &assume.join("FalseAssume.tla"),
                &assume.join(format!("{property}.cfg")),
                workers,
                false,
            );
            assert_eq!(report["verdict"], "assumption-failure", "{report}");
            let report = check(&failing, &config, workers, false);
            assert_eq!(report["verdict"], "evaluation-error", "{report}");
            assert_eq!(report["tlc"]["code"], 2179, "{report}");
        }
    }
    std::fs::remove_dir_all(dir).expect("remove fixture");
}

const LATER: &str = r"---- MODULE Later ----
EXTENDS Naturals, TLC
CONSTANT S
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
AE0 == []<>(x = 0)
AE1 == []<>(x = 1)
P == AE0 <=> AE1
Q == CASE TRUE -> AE0 [] OTHER -> AE1
E == \E i \in {0, 1} : []<>(x = i) <=> AE0
EA == \E i \in {0} : \A j \in {1} : ([]<>(x = i) <=> []<>(x = j))
AE == \A i \in {0} : \E j \in {1} : ([]<>(x = i) <=> []<>(x = j))
Moves == <><<Next>>_x
Sym == Permutations(S)
====
";

/// Checks `Later` under `--compat=tlc` with `cfg` after `SPECIFICATION Spec`,
/// at 1 and 4 workers, in a directory private to `case`; both reports must
/// agree.
fn later(case: &str, cfg: &str) -> serde_json::Value {
    let dir =
        std::env::temp_dir().join(format!("dive-startup-later-{}-{case}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let module = dir.join("Later.tla");
    let config = dir.join("Later.cfg");
    std::fs::write(&module, LATER).expect("module");
    std::fs::write(
        &config,
        format!("CONSTANT S = {{s1, s2}}\nSPECIFICATION Spec\n{cfg}\n"),
    )
    .expect("config");
    let one = check(&module, &config, 1, true);
    let four = check(&module, &config, 4, true);
    std::fs::remove_dir_all(dir).expect("remove fixture");
    assert_eq!(one["message"], four["message"], "{cfg}: {one} {four}");
    assert_eq!(one["tlc"], four["tlc"], "{cfg}: {one} {four}");
    one
}

fn location(line: u32, from: u32, to: u32) -> String {
    format!(
        "TLC cannot handle the temporal formula line {line}, col {from} to line {line}, col {to} of module Later"
    )
}

#[test]
fn compat_reports_the_first_equivalence_when_a_later_property_cannot_be_planned() {
    // TLC stops at P's `<=>` before it reaches Q's temporal CASE, which dive
    // cannot plan.
    let report = later("later-case", "PROPERTY P Q");
    assert_startup_error(&report, 2213, "TLC_LIVE_CANNOT_HANDLE_FORMULA", EQUIVALENCE);
    assert_eq!(report["message"], location(10, 6, 16), "{report}");
}

#[test]
fn compat_names_the_outermost_bounded_exists_around_an_equivalence() {
    // TLC's bounded `\E` conversion raises the 2213 of its body again on
    // itself; `\A` passes the inner location through.
    for (property, line, from, to) in [("E", 12, 6, 42), ("EA", 13, 7, 65), ("AE", 14, 22, 65)] {
        let report = later(property, &format!("PROPERTY {property}"));
        assert_startup_error(&report, 2213, "TLC_LIVE_CANNOT_HANDLE_FORMULA", EQUIVALENCE);
        assert_eq!(
            report["message"],
            location(line, from, to),
            "{property}: {report}"
        );
    }
}

#[test]
fn compat_reports_the_startup_error_before_checking_symmetry_unreduced() {
    let report = later("symmetry-iff", "SYMMETRY Sym\nPROPERTY P");
    assert_startup_error(&report, 2213, "TLC_LIVE_CANNOT_HANDLE_FORMULA", EQUIVALENCE);
    assert_eq!(report["message"], location(10, 6, 16), "{report}");
    let report = later("symmetry-moves", "SYMMETRY Sym\nPROPERTY Moves");
    assert_startup_error(&report, 2214, "TLC_LIVE_WRONG_FORMULA_FORMAT", ACTION);
    // A property TLC accepts is checked unreduced, the TLC profile's
    // default (D-005); only an explicit `--symmetry-liveness=tlc` refuses.
    let report = later("symmetry-accepted", "SYMMETRY Sym\nPROPERTY AE0");
    assert_eq!(report["verdict"], "success", "{report}");
    assert_eq!(
        report["symmetry_liveness"]["effective"], "unreduced",
        "{report}"
    );
}
