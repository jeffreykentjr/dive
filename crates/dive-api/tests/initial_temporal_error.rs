//! A temporal property `<>S` whose `S` fails on an initial state: TLC reports
//! `GENERAL` (exit 255) with the Init counts ahead of every later ending
//! (#1716, corpus `temporal-init-error-order`).
use crate::refused;

use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, ExitConvention};
use serde_json::Value;

type TestResult = Result<(), Box<dyn std::error::Error>>;

const CORPUS: &str = "temporal-init-error-order";

const SEVERAL: &str = "temporal property errors on several initial states";
const UNORDERED: &str = "a temporal property's error on an initial state that Core cannot place";
const SHAPE: &str = "a temporal property's state predicate that fails on an initial state outside";

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn report(name: &str, tlc: bool, workers: usize) -> Result<Value, Box<dyn std::error::Error>> {
    let result = dive_api::check_file(&CheckRequest {
        file: root().join(format!(
            "conformance/corpus/{CORPUS}/specifications/{name}/{name}.tla"
        )),
        compat_tlc: tlc,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    })?;
    Ok(result.to_json_with_exit_convention(ExitConvention::Tlc))
}

fn golden(name: &str) -> Result<Value, Box<dyn std::error::Error>> {
    Ok(serde_json::from_slice(&std::fs::read(root().join(format!(
        "conformance/golden/tlc-2026.10.06.014338/{CORPUS}/specifications/{name}/{name}.cfg.json"
    )))?)?)
}

#[test]
fn the_initial_error_precedes_deadlock_liveness_and_later_violations() -> TestResult {
    reported(&["NoViol", "ErrFirst", "DeadOther", "LiveViol"])
}

/// An initial state a `CONSTRAINT` excludes is not counted, as in TLC, and the error on a kept one is reported with TLC's counts.
#[test]
fn constraint_excluded_initial_states_are_skipped() -> TestResult {
    reported(&["ConsDead", "ConsInv", "ConsOnly"])
}

/// Errors on several initial states or in several properties, an error the
/// walk cannot place in TLC's enumeration of Init, a non-Boolean `S`, and a
/// failing state predicate in a shape other than `<>S` are refused by name,
/// never reported with the check's own ending.
#[test]
fn errors_core_does_not_order_are_refused() -> TestResult {
    for (name, feature) in [
        ("TwoPropsSame", SEVERAL),
        ("BigDead", UNORDERED),
        ("NonBool", SHAPE),
        ("OpArgs", SHAPE),
        ("Inst", SHAPE),
        ("LeadsTo", SHAPE),
        ("WfImplies", SHAPE),
    ] {
        // TLC reports the error.
        assert_eq!(golden(name)?["result"]["exit_code"], 255, "{name}");
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = report(name, tlc, workers)?;
                let exit = u8::try_from(actual["exit_code"].as_u64().unwrap_or(255))?;
                refused::assert_refused(&actual, exit, feature);
            }
        }
    }
    Ok(())
}

/// Errors on several initial states (exit 75 in TLC, which the harness keeps
/// no golden for) are refused by name.
#[test]
fn errors_on_several_initial_states_are_refused() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-1729-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    for (name, properties, defs) in [
        (
            "MultiErr",
            "PROPERTY Live",
            "Init == x \\in {0, 1, 2}\nLive == <>(x < 2 => 1 \\div (x - x) = 0)",
        ),
        (
            "TwoProps",
            "PROPERTIES P0 P1",
            "Init == x \\in {0, 1}\nP0 == <>(x = 0 => 1 \\div x = 0)\nP1 == <>(x = 1 => 1 \\div (x - 1) = 0)",
        ),
    ] {
        let file = dir.join(format!("{name}.tla"));
        std::fs::write(
            &file,
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n{defs}\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n====\n"
            ),
        )?;
        std::fs::write(
            file.with_extension("cfg"),
            format!("SPECIFICATION Spec\n{properties}\n"),
        )?;
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = dive_api::check_file(&CheckRequest {
                    file: file.clone(),
                    compat_tlc: tlc,
                    workers: Some(workers),
                    seed: Some(0),
                    fp: Some(0),
                    ..CheckRequest::default()
                })?
                .to_json_with_exit_convention(ExitConvention::Tlc);
                let exit = u8::try_from(actual["exit_code"].as_u64().unwrap_or(255))?;
                refused::assert_refused(&actual, exit, SEVERAL);
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

/// TLC checks the invariants on an initial state that a `CONSTRAINT` excludes,
/// and stops there: `x = 2`, where `Live` is undefined, is not enumerated.
#[test]
fn an_excluded_initial_state_that_violates_an_invariant_ends_init() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-excluded-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Excluded.tla");
    std::fs::write(
        &file,
        "---- MODULE Excluded ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1, 2}\n\
         Next == x' = x\nCon == x # 1\nInv == x # 1\n\
         Live == <>(x = 2 => 1 \\div (x - 2) = 0)\nSpec == Init /\\ [][Next]_x\n====\n",
    )?;
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nCONSTRAINT Con\nINVARIANT Inv\nPROPERTY Live\n",
    )?;
    for tlc in [false, true] {
        let actual = dive_api::check_file(&CheckRequest {
            file: file.clone(),
            compat_tlc: tlc,
            workers: Some(1),
            ..CheckRequest::default()
        })?
        .to_json_with_exit_convention(ExitConvention::Tlc);
        assert_eq!(actual["exit_code"], 12, "{actual}");
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

fn reported(names: &[&str]) -> TestResult {
    for &name in names {
        let expected = golden(name)?;
        let expected = &expected["result"];
        assert_eq!(expected["verdict_code"], 1000, "{name}");
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = report(name, tlc, workers)?;
                let at = format!("{name}/tlc={tlc}/w{workers}");
                assert_eq!(actual["verdict"], "evaluation-error", "{at}: {actual}");
                assert_eq!(actual["error_site"], "temporal-initial-state", "{at}");
                assert_eq!(actual["tlc"]["code"], 1000, "{at}");
                assert_eq!(actual["tlc"]["name"], "GENERAL", "{at}");
                assert_eq!(actual["tlc"]["exit_status"], expected["exit_code"], "{at}");
                assert_eq!(actual["tlc"]["verified"], true, "{at}");
                assert!(actual["counterexample"].is_null(), "{at}");
                assert!(actual["diagnostic_witness"].is_null(), "{at}");
                assert_eq!(actual["error_witness"]["version"], 9, "{at}");
                for (field, oracle) in [
                    ("distinct", "distinct_states"),
                    ("generated", "states_generated"),
                    ("left_on_queue", "states_left_on_queue"),
                    ("depth", "depth"),
                ] {
                    assert_eq!(
                        actual["statistics"][field], expected["counts"][oracle],
                        "{at}/{field}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn an_earlier_invariant_violation_still_wins() -> TestResult {
    let expected = golden("InvOther")?;
    assert_eq!(expected["result"]["verdict_code"], 2107);
    for tlc in [false, true] {
        let actual = report("InvOther", tlc, 1)?;
        assert_eq!(actual["verdict"], "invariant-violation", "{actual}");
        assert_eq!(actual["property"], "Inv");
    }
    Ok(())
}

#[test]
fn an_error_behind_an_initial_violation_is_refused() -> TestResult {
    // TLC prints the violation's trace and then reports the error.
    for name in ["InvSame", "InvLater"] {
        assert_eq!(golden(name)?["result"]["verdict_code"], 1000);
        for tlc in [false, true] {
            let actual = report(name, tlc, 1)?;
            let exit = u8::try_from(actual["exit_code"].as_u64().unwrap_or(255))?;
            refused::assert_refused(
                &actual,
                exit,
                "a temporal property's error on an initial state at or before one that violates an invariant",
            );
        }
    }
    Ok(())
}
