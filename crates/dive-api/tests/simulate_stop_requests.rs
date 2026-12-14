//! Simulation's `TLCGet("diameter")`, `TLCGet("duration")` and
//! `TLCSet("exit", ...)` (D-057): the trace number, elapsed time only where
//! it chooses when to stop, and a requested stop reported as a stop. Every
//! retained trace is independently validated, in both profiles and at 1 and
//! 4 workers.

use dive_api::{SimulateRequest, simulate_file};
use serde_json::Value;
use std::path::PathBuf;

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Removes a per-test scratch directory.
struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn written(body: &str, cfg: &str) -> Result<(Scratch, PathBuf)> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let directory = std::env::temp_dir().join(format!(
        "dive-sim-stop-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir(&directory)?;
    let file = directory.join("Stops.tla");
    std::fs::write(
        &file,
        format!(
            "---- MODULE Stops ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             Init == x = 0\nNext == x' = 1 - x\n{body}\n====\n"
        ),
    )?;
    std::fs::write(file.with_extension("cfg"), cfg)?;
    Ok((Scratch(directory), file))
}

fn run(file: &std::path::Path, compat_tlc: bool, workers: usize, traces: u64) -> Result<Value> {
    Ok(simulate_file(&{
        let mut built = SimulateRequest::default();
        built.file = file.to_path_buf();
        built.compat_tlc = compat_tlc;
        built.seed = Some(1);
        built.traces = traces;
        built.depth = Some(4);
        built.workers = Some(workers);
        built
    })?
    .to_json())
}

/// Runs `body` with `cfg` in both profiles at 1 and 4 workers, checks that
/// every retained trace validated, and returns the four reports.
fn runs(body: &str, cfg: &str, traces: u64) -> Result<Vec<Value>> {
    let (_scratch, file) = written(body, cfg)?;
    let mut reports = Vec::new();
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let report = run(&file, compat_tlc, workers, traces)?;
            for trace in report["traces"].as_array().into_iter().flatten() {
                assert_eq!(trace["validation"]["result"], "valid", "{report}");
            }
            reports.push(report);
        }
    }
    Ok(reports)
}

/// `TLCGet("diameter")` is the trace's 1-based number, 0 in the initial
/// state's checks: the invariant first fails in trace 3, at its second
/// state, whatever the worker count, and the validator reads the number
/// from the document.
#[test]
fn diameter_is_the_trace_number() -> Result {
    for report in runs(
        "Inv == TLCGet(\"diameter\") < 3",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        10,
    )? {
        assert_eq!(report["result"], "violation", "{report}");
        assert_eq!(report["violation_validated"], true, "{report}");
        assert_eq!(report["statistics"]["traces_started"], 3, "{report}");
        let index = report["observed_violation"]["trace"].as_u64().unwrap_or(0);
        let trace = &report["traces"][usize::try_from(index)?];
        assert_eq!(trace["document"]["trace_number"], 3, "{report}");
        assert_eq!(
            trace["document"]["states"].as_array().map(Vec::len),
            Some(2),
            "{report}"
        );
    }
    Ok(())
}

/// Without the document's `trace_number`, the validator does not know
/// `TLCGet("diameter")` after the first state's checks and refuses by name;
/// with another number the claimed violation does not hold.
#[test]
fn the_validator_reads_the_recorded_trace_number() -> Result {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    let (_scratch, file) = written(
        "Inv == TLCGet(\"diameter\") < 3",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    let report = run(&file, false, 1, 10)?;
    let index = report["observed_violation"]["trace"].as_u64().unwrap_or(0);
    let mut document = report["traces"][usize::try_from(index)?]["document"].clone();
    let spec = SpecModel::load(&file, &file.with_extension("cfg"), &TraceOptions::default())?;
    let recorded = spec.validate(&TraceDoc::from_json(&document)?);
    assert_eq!(recorded.validation, Validation::Valid, "{document}");
    document["trace_number"] = 2.into();
    let other = spec.validate(&TraceDoc::from_json(&document)?);
    assert!(
        matches!(other.validation, Validation::Invalid(_)),
        "{:?}",
        other.validation
    );
    if let Some(fields) = document.as_object_mut() {
        fields.remove("trace_number");
    }
    let missing = spec.validate(&TraceDoc::from_json(&document)?);
    assert!(
        matches!(&missing.validation, Validation::Unsupported(why) if why.contains("diameter")),
        "{:?}",
        missing.validation
    );
    Ok(())
}

/// The document records its run's trace count with the trace number, and a
/// number beyond it is rejected: as unreadable while the document records
/// the run, and as invalid by a validator bound to the run without it.
#[test]
fn a_trace_number_beyond_the_run_is_rejected() -> Result {
    use dive_api::trace::{RunMode, SpecModel, TraceDoc, TraceOptions, Validation};
    let (_scratch, file) = written(
        "Inv == TLCGet(\"diameter\") < 3",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    for compat_tlc in [false, true] {
        let report = run(&file, compat_tlc, 1, 10)?;
        let index = report["observed_violation"]["trace"].as_u64().unwrap_or(0);
        let mut document = report["traces"][usize::try_from(index)?]["document"].clone();
        let recorded = TraceDoc::from_json(&document)?;
        let simulation = recorded.run.clone().ok_or("the document records its run")?;
        assert_eq!(simulation.simulation.traces, Some(10), "{document}");
        let spec = SpecModel::load(
            &file,
            &file.with_extension("cfg"),
            &TraceOptions {
                compat_tlc,
                run: Some((1, usize::from(compat_tlc))),
                run_mode: RunMode::Simulate(simulation.simulation.clone()),
                run_workers: Some(simulation.workers),
                ..TraceOptions::default()
            },
        )?;
        assert_eq!(
            spec.validate(&recorded).validation,
            Validation::Valid,
            "{document}"
        );
        for forged in [11_u64, 1000] {
            document["trace_number"] = forged.into();
            let unreadable = TraceDoc::from_json(&document).err().unwrap_or_default();
            assert!(
                unreadable.contains("beyond the run's 10 traces"),
                "{forged}: {unreadable}"
            );
            let mut unrecorded = document.clone();
            if let Some(fields) = unrecorded.as_object_mut() {
                fields.remove("run");
            }
            let beyond = spec.validate(&TraceDoc::from_json(&unrecorded)?);
            assert!(
                matches!(&beyond.validation, Validation::Invalid(why) if format!("{why:?}").contains("of a run of 10 traces")),
                "{forged}: {:?}",
                beyond.validation
            );
        }
    }
    Ok(())
}

/// `TLCSet("exit", TRUE)` stops the run after the trace that requested it,
/// reported as a stop and never as success.
#[test]
fn exit_is_a_reported_stop() -> Result {
    for report in runs(
        "Stop == TLCSet(\"exit\", TLCGet(\"diameter\") > 2)",
        "INIT Init\nNEXT Next\nCONSTRAINT Stop\n",
        10,
    )? {
        assert_eq!(report["result"], "stopped", "{report}");
        assert_eq!(report["termination"], "stop-request", "{report}");
        assert_eq!(report["exit_code"], 5, "{report}");
        assert_eq!(report["statistics"]["traces_started"], 3, "{report}");
        let message = report["message"].as_str().unwrap_or_default();
        assert!(
            message.contains("TLCSet(\"exit\", TRUE) stopped the run in trace 3"),
            "{report}"
        );
    }
    Ok(())
}

/// A violation found before the stop decides the run, with its validated
/// trace.
#[test]
fn a_violation_before_the_stop_decides() -> Result {
    for report in runs(
        "Stop == TLCSet(\"exit\", TLCGet(\"diameter\") > 2)\nInv == x = 0",
        "INIT Init\nNEXT Next\nCONSTRAINT Stop\nINVARIANT Inv\n",
        10,
    )? {
        assert_eq!(report["result"], "violation", "{report}");
        assert_eq!(report["violation_validated"], true, "{report}");
        assert_eq!(report["statistics"]["traces_started"], 1, "{report}");
    }
    Ok(())
}

/// `TLCGet("duration")` in the condition of `TLCSet("exit", ...)` only
/// chooses when to stop; under the `StopAfter` shape of `SmokeEWD998`, no stop is
/// reached in a short run and every trace is sampled and validated.
#[test]
fn duration_in_an_exit_condition_is_read() -> Result {
    for report in runs(
        "StopAfter ==\n    TLCGet(\"config\").mode = \"simulate\" =>\n    \
         \\/ TLCSet(\"exit\", TLCGet(\"duration\") > 1000)\n    \
         \\/ TLCSet(\"exit\", TLCGet(\"diameter\") > 100)",
        "INIT Init\nNEXT Next\nCONSTRAINT StopAfter\n",
        5,
    )? {
        assert_eq!(report["result"], "sampled", "{report}");
        assert_eq!(report["statistics"]["traces_started"], 5, "{report}");
    }
    Ok(())
}

/// Anywhere else, `TLCGet("duration")` could change a result, so it is
/// refused by name: in an invariant, through a definition, and in an exit
/// condition that is not a comparison.
#[test]
fn duration_elsewhere_is_refused() -> Result {
    let cases = [
        (
            "Inv == TLCGet(\"duration\") >= 0",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "D == TLCGet(\"duration\")\nStop == TLCSet(\"exit\", D > 1)",
            "INIT Init\nNEXT Next\nCONSTRAINT Stop\n",
        ),
        (
            "Stop == TLCSet(\"exit\", TLCGet(\"duration\") > 1 /\\ x = 1)",
            "INIT Init\nNEXT Next\nCONSTRAINT Stop\n",
        ),
    ];
    for (body, cfg) in cases {
        let (_scratch, file) = written(body, cfg)?;
        for compat_tlc in [false, true] {
            let report = run(&file, compat_tlc, 1, 5)?;
            assert_eq!(report["result"], "unsupported", "{body}: {report}");
            let message = report["message"].as_str().unwrap_or_default();
            assert!(
                message.contains("TLCGet(\"duration\") outside the comparison"),
                "{body}: {report}"
            );
        }
    }
    Ok(())
}

/// `TLCSet("exit", FALSE)` changes nothing, and other registers stay
/// refused by name.
#[test]
fn other_keys_keep_their_behaviour() -> Result {
    for report in runs(
        "Stop == TLCSet(\"exit\", x > 5)",
        "INIT Init\nNEXT Next\nCONSTRAINT Stop\n",
        5,
    )? {
        assert_eq!(report["result"], "sampled", "{report}");
    }
    let (_scratch, file) = written(
        "Stop == TLCSet(1, x)",
        "INIT Init\nNEXT Next\nCONSTRAINT Stop\n",
    )?;
    match run(&file, false, 1, 5) {
        Ok(report) => assert_eq!(report["result"], "unsupported", "{report}"),
        Err(error) => assert!(error.to_string().contains("TLCSet"), "{error}"),
    }
    Ok(())
}
