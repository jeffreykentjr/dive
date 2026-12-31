//! An evaluation error in `Init`, an invariant or a safety property ends a
//! simulation with the error, its check and a trace to the state that has no
//! value, as in `dive check` (#2952). The trace claims the error and the
//! independent validator confirms it.

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{SimulateRequest, simulate_file};
use serde_json::{Value, json};
use std::path::PathBuf;

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn source(body: &str) -> String {
    format!("---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\n{body}\n====\n")
}

fn simulate(body: &str, config: &str, workers: usize, compat: bool) -> Result<(u8, Value)> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let directory = std::env::temp_dir().join(format!(
        "dive-sim-check-errors-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir(&directory)?;
    let scratch = Scratch(directory);
    let file = scratch.0.join("M.tla");
    std::fs::write(&file, source(body))?;
    std::fs::write(file.with_extension("cfg"), config)?;
    let mut request = SimulateRequest::default();
    request.file = file;
    request.seed = Some(1);
    request.traces = 20;
    request.depth = Some(10);
    request.workers = Some(workers);
    request.compat_tlc = compat;
    let report = simulate_file(&request)?;
    Ok((report.exit_code(), report.to_json()))
}

const STEPS: &str = "Init == n = 0\nNext == n < 5 /\\ n' = n + 1\n";
const NAMED: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// Each check without a value ends the run with its name, its state and a
/// valid trace that claims the error; another class of error, an earlier
/// state or another name refutes the claim.
#[test]
fn a_check_without_a_value_ends_with_a_confirmed_error() -> Result {
    for (error, ec) in [
        ("n + \"1\" = 2", "TLC_MODULE_ARGUMENT_ERROR"),
        ("[a |-> n].b = 1", "GENERAL"),
        ("<<n>>[2] = 1", "TLC_MODULE_APPLYING_TO_WRONG_VALUE"),
        ("\\E i \\in Nat : i < 0", "TLC_QUANTIFIER_BOUND"),
        (
            "ENABLED (\\E i \\in Nat : i < 0 /\\ n' = i)",
            "TLC_QUANTIFIER_BOUND",
        ),
        ("n", "TLC_EXPECTED_VALUE"),
    ] {
        for (claim, text) in [("INVARIANT", "invariant"), ("PROPERTY", "property")] {
            let check = if text == "invariant" {
                format!("P == IF n < 2 THEN TRUE ELSE {error}")
            } else {
                format!("P == [][IF n < 1 THEN TRUE ELSE {error}]_n")
            };
            let config = format!("{NAMED}{claim} P\n");
            for workers in [1, 4] {
                let (exit, report) = simulate(&format!("{STEPS}{check}"), &config, workers, false)?;
                let what = format!("{text} {error}, {workers} workers ({ec}): {report}");
                assert_eq!(report["result"], "evaluation-error", "{what}");
                assert_eq!(exit, 13, "{what}");
                let message = report["message"].as_str().unwrap_or_default();
                assert!(
                    message.starts_with(&format!("{text} P has no value in state 3: ")),
                    "{what}"
                );
                let trace = report["traces"].as_array().and_then(|traces| traces.last());
                let trace = trace.ok_or("no trace")?;
                assert_eq!(trace["validation"]["result"], "valid", "{what}");
                let word = &trace["document"];
                assert_eq!(word["states"].as_array().map(Vec::len), Some(3), "{what}");
                let model = SpecModel::from_source(
                    "M.tla",
                    &source(&format!("{STEPS}{check}")),
                    &config,
                    &TraceOptions::default(),
                )?;
                let read = |word: &Value| -> Result<Validation> {
                    Ok(model.try_validate(&TraceDoc::from_json(word)?)?.validation)
                };
                assert_eq!(read(word)?, Validation::Valid, "{what}");
                let mut other = word.clone();
                other["ending"]["ec"] = json!("TLC_VALUE_ASSERT_FAILED");
                assert!(matches!(read(&other)?, Validation::Invalid(_)), "{what}");
                let mut early = word.clone();
                early["states"].as_array_mut().and_then(Vec::pop);
                assert_ne!(read(&early).ok(), Some(Validation::Valid), "{what}");
            }
        }
    }
    Ok(())
}

/// `Init`, a constraint on an initial state and an initial predicate.
#[test]
fn an_initial_error_is_confirmed_by_reading_it_again() -> Result {
    let next = "Next == n' = n";
    for (body, config, state) in [
        (
            format!("Init == n = 0 /\\ n + \"1\" = 2\n{next}"),
            "",
            false,
        ),
        (format!("Init == n = [a |-> 1].b\n{next}"), "", false),
        (
            format!("Init == n = 0\nC == n + \"1\" = 2\n{next}"),
            "CONSTRAINT C\n",
            false,
        ),
        (
            format!("Init == n = 0\nP == n + \"1\" = 2\n{next}"),
            "INVARIANT P\n",
            true,
        ),
        (
            format!("Init == n = 0\nP == n + \"1\" = 2\n{next}"),
            "PROPERTY P\n",
            true,
        ),
    ] {
        let (exit, report) = simulate(&body, &format!("{NAMED}{config}"), 1, false)?;
        assert_eq!(report["result"], "evaluation-error", "{body}: {report}");
        assert_eq!(exit, 13, "{body}: {report}");
        let message = report["message"].as_str().unwrap_or_default();
        assert_eq!(
            message.contains("P has no value in state 1"),
            state,
            "{report}"
        );
        let traces = report["traces"].as_array().map_or(0, Vec::len);
        assert_eq!(traces, usize::from(state), "{report}");
    }
    Ok(())
}

/// The exit codes of `--compat=tlc` are TLC's.
#[test]
fn compat_ends_with_the_exit_of_tlc() -> Result {
    for (claim, check, exit) in [
        ("INVARIANT", "P == n < 2 \\/ n + \"1\" = 2", 76),
        ("PROPERTY", "P == [][n < 2 \\/ n + \"1\" = 2]_n", 13),
    ] {
        let config = format!("{NAMED}{claim} P\n");
        let (actual, report) = simulate(&format!("{STEPS}{check}"), &config, 1, true)?;
        assert_eq!(report["result"], "evaluation-error", "{report}");
        assert_eq!(actual, exit, "{report}");
    }
    Ok(())
}
