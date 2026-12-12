//! `TLCGet("config")`, `TLCGet("duration")` and `TLCSet("exit", _)` in
//! `dive simulate` on Core (D-055), in both profiles at 1 and 4 workers:
//! the shape of the Examples' `SmokeEWD998` constraint, and a stop that the
//! report names and `--seed S --traces k` replays.
use dive_api::{SimulateRequest, simulate_file};
use serde_json::Value;
use std::path::{Path, PathBuf};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

/// A scratch directory, removed when dropped.
struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn scratch(name: &str, stop: &str) -> Result<Scratch> {
    let dir = std::env::temp_dir().join(format!(
        "dive-simulate-exit-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             ASSUME TLCGet(\"config\").mode \\in {{\"generate\", \"simulate\"}}\n\
             Init == x = 0\nNext == x' = x + 1 \\/ x' = x + 2\n\
             Stop == TLCGet(\"config\").mode = \"simulate\" => {stop}\n\
             Inv == x < 100\n====\n"
        ),
    )?;
    std::fs::write(
        dir.join("M.cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT Stop\nINVARIANT Inv\n",
    )?;
    Ok(Scratch(dir))
}

fn request(dir: &Path, compat_tlc: bool, workers: usize, traces: u64) -> SimulateRequest {
    let mut built = SimulateRequest::default();
    built.file = dir.join("M.tla");
    built.compat_tlc = compat_tlc;
    built.seed = Some(11);
    built.traces = traces;
    built.depth = Some(6);
    built.workers = Some(workers);
    built.keep_traces = Some(traces);
    built
}

/// The traces' states and validations, without the run's trace and worker
/// counts that each document records.
fn sampled(document: &Value) -> Value {
    let mut traces = document["traces"].clone();
    for trace in traces.as_array_mut().into_iter().flatten() {
        if let Some(run) = trace["document"]["run"].as_object_mut() {
            run.remove("traces");
            run.remove("worker");
        }
    }
    traces
}

fn validated(document: &Value) {
    assert_eq!(document["engine"], "core", "{document}");
    assert_eq!(document["result"], "sampled", "{document}");
    for trace in document["traces"].as_array().into_iter().flatten() {
        assert_eq!(trace["validation"]["result"], "valid", "{document}");
    }
}

/// The Examples' smoke-test constraint: `duration` is read on every state,
/// the exit never fires, and the report claims no stop.
#[test]
fn a_smoke_constraint_reads_the_clock_and_claims_no_stop() -> Result {
    let dir = scratch(
        "smoke",
        r#"\/ TLCSet("exit", TLCGet("duration") > 100000)
             \/ TLCSet("exit", TLCGet("diameter") > 100)"#,
    )?;
    for compat in [false, true] {
        for workers in [1, 4] {
            let document = simulate_file(&request(&dir.0, compat, workers, 20))?.to_json();
            validated(&document);
            assert_eq!(document["exit"], Value::Null, "{document}");
            assert_eq!(document["clock_read"], true);
            assert_eq!(document["statistics"]["traces_started"], 20);
            assert_eq!(document["statistics"]["scope"], "complete-request");
        }
    }
    Ok(())
}

/// A stop the report names with the seed, replayed by `--traces k`.
#[test]
fn a_reported_stop_replays_with_its_seed_and_trace_count() -> Result {
    let dir = scratch("stop", r#"TLCSet("exit", x = 11)"#)?;
    for compat in [false, true] {
        let mut stops = Vec::new();
        for workers in [1, 4] {
            let stopped = simulate_file(&request(&dir.0, compat, workers, 200))?.to_json();
            validated(&stopped);
            let at = stopped["exit"]["trace"]
                .as_u64()
                .ok_or_else(|| format!("no stop: {stopped}"))?;
            assert!(at > 0);
            assert_eq!(stopped["exit"]["traces_before"], at);
            assert_eq!(stopped["exit"]["seed"], 11);
            assert_eq!(stopped["clock_read"], false);
            assert_eq!(stopped["statistics"]["traces_started"], at);
            assert_eq!(stopped["statistics"]["scope"], "completed-prefix");
            let note = format!(
                "TLCSet(\"exit\", TRUE) stopped the run at trace {at}, which is discarded \
                 (D-055); the run is the {at} trace(s) before it. `--seed 11 --traces {at}` \
                 replays them."
            );
            assert!(
                stopped["notes"]
                    .as_array()
                    .is_some_and(|notes| notes.iter().any(|n| n == &Value::from(note.clone()))),
                "{stopped}"
            );
            let replay = simulate_file(&request(&dir.0, compat, workers, at))?.to_json();
            validated(&replay);
            assert_eq!(replay["exit"], Value::Null);
            assert_eq!(sampled(&replay), sampled(&stopped));
            assert_eq!(
                replay["statistics"]["generated"],
                stopped["statistics"]["generated"]
            );
            stops.push((at, sampled(&stopped)));
        }
        assert_eq!(stops[0], stops[1], "compat {compat}");
    }
    Ok(())
}
