//! A temporal property `<>S` whose `S` fails on an initial state: TLC reports
//! `GENERAL` (exit 255) with the Init counts ahead of every later ending
//! (#1716, corpus `temporal-init-error-order`).
#[path = "support/refused.rs"]
mod refused;

use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, ExitConvention};
use serde_json::Value;

type TestResult = Result<(), Box<dyn std::error::Error>>;

const CORPUS: &str = "temporal-init-error-order";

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
    for name in ["NoViol", "ErrFirst", "DeadOther", "LiveViol"] {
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
