//! `TLC!JavaTime` is one value for the whole run (D-054): `TLC.tla` defines
//! it as the constant `CHOOSE n \in Nat`. The run reads the clock once at
//! start-up, or takes `--java-time`, and reports the value. Every evaluation,
//! every worker and every simulated trace sees it, and the independent
//! validator replays it from the trace document. TLC instead reads the clock
//! on each call.
#![allow(clippy::expect_used, reason = "fixture setup and exact report checks")]

use std::path::{Path, PathBuf};

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, SimulateRequest, check_file, simulate_file};
use serde_json::{Value, json};

mod tempdir {
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    pub struct Dir(pub PathBuf);

    impl Dir {
        pub fn new(label: &str) -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "dive-java-time-{label}-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir_all(&path).expect("scratch directory");
            Self(path)
        }
    }

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

/// A module reading `JavaTime` at start-up, in `Init`, in `Next` and in an
/// invariant, with `extra` appended; its configuration is `cfg`.
fn spec(dir: &tempdir::Dir, name: &str, extra: &str, cfg: &str) -> PathBuf {
    let file = dir.0.join(format!("{name}.tla"));
    std::fs::write(
        &file,
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLES x, n\n\
             Stamp == JavaTime\nASSUME JavaTime = Stamp\n\
             Init == x = JavaTime /\\ n = 0\n\
             Next == n < 3 /\\ n' = n + 1 /\\ x' = JavaTime\n\
             Same == x = JavaTime\n{extra}====\n"
        ),
    )
    .expect("module");
    std::fs::write(file.with_extension("cfg"), cfg).expect("configuration");
    file
}

fn check(file: &Path, compat_tlc: bool, workers: usize, java_time: Option<u32>) -> Value {
    let report = check_file(&CheckRequest {
        file: file.to_path_buf(),
        config: Some(file.with_extension("cfg")),
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        java_time,
        compat_tlc,
        ..CheckRequest::default()
    })
    .expect("check runs");
    report.to_json()
}

#[test]
fn every_evaluation_and_worker_sees_one_value() {
    let dir = tempdir::Dir::new("check");
    let file = spec(
        &dir,
        "JtSame",
        "",
        "INIT Init\nNEXT Next\nINVARIANT Same\nCHECK_DEADLOCK FALSE\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let report = check(&file, compat_tlc, workers, Some(5));
            assert_eq!(report["verdict"], "success", "{report}");
            assert_eq!(report["statistics"]["distinct"], 4, "{report}");
            assert_eq!(report["options"]["java_time"], 5, "{report}");
            assert_eq!(report["options"]["java_time_source"], "flag", "{report}");
        }
        // Without --java-time the clock is read once and reported.
        let report = check(&file, compat_tlc, 4, None);
        assert_eq!(report["verdict"], "success", "{report}");
        assert_eq!(report["options"]["java_time_source"], "clock", "{report}");
        let time = report["options"]["java_time"]
            .as_u64()
            .expect("a reported value");
        assert!(time <= u64::from(dive_eval::JAVA_TIME_MAX), "{report}");
    }
    // A spec that never reads JavaTime reports no clock value.
    let other = dir.0.join("JtNone.tla");
    std::fs::write(
        &other,
        "---- MODULE JtNone ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    )
    .expect("module");
    std::fs::write(other.with_extension("cfg"), "INIT Init\nNEXT Next\n").expect("configuration");
    let report = check(&other, false, 1, None);
    assert_eq!(report["verdict"], "success", "{report}");
    assert_eq!(report["options"]["java_time"], Value::Null, "{report}");
    assert_eq!(report["options"]["java_time_source"], "clock", "{report}");
}

#[test]
fn a_counterexample_records_and_replays_the_value() {
    let dir = tempdir::Dir::new("violation");
    let file = spec(
        &dir,
        "JtViolation",
        "Small == x < 5\n",
        "INIT Init\nNEXT Next\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let report = check(&file, compat_tlc, workers, Some(5));
            assert_eq!(report["verdict"], "invariant-violation", "{report}");
            assert_eq!(
                report["counterexample"]["trace"]["java_time"], 5,
                "{report}"
            );
        }
        let report = check(&file, compat_tlc, 1, Some(5));
        let document =
            TraceDoc::from_json(&report["counterexample"]["trace"]).expect("trace document");
        assert_eq!(document.java_time, Some(5));
        let validate = |java_time: Option<u32>| {
            let model = SpecModel::load(
                &file,
                &file.with_extension("cfg"),
                &TraceOptions {
                    compat_tlc,
                    java_time,
                    ..TraceOptions::default()
                },
            );
            model.map(|model| model.validate(&document).validation)
        };
        assert_eq!(validate(Some(5)).expect("model"), Validation::Valid);
        // Under another value the recorded states are not the behavior.
        assert!(
            matches!(validate(Some(6)), Ok(Validation::Invalid(_)) | Err(_)),
            "{:?}",
            validate(Some(6))
        );
        // Without a value, JavaTime is refused by name.
        let refused = format!("{:?}", validate(None));
        assert!(refused.contains("JavaTime"), "{refused}");
    }
}

#[test]
fn simulation_fixes_the_value_for_every_trace_and_worker() {
    let dir = tempdir::Dir::new("simulate");
    let file = spec(
        &dir,
        "JtSimulate",
        "",
        "INIT Init\nNEXT Next\nINVARIANT Same\nCHECK_DEADLOCK FALSE\n",
    );
    for compat_tlc in [false, true] {
        let mut reports = Vec::new();
        for workers in [1, 4] {
            let mut request = SimulateRequest::default();
            request.file = file.clone();
            request.compat_tlc = compat_tlc;
            request.seed = Some(3);
            request.java_time = Some(7);
            request.traces = 8;
            request.depth = Some(5);
            request.workers = Some(workers);
            request.keep_traces = Some(dive_api::KEEP_ALL_TRACES);
            let report = simulate_file(&request).expect("simulation").to_json();
            assert_eq!(report["result"], "sampled", "{}", report["message"]);
            assert_eq!(report["options"]["java_time"], 7, "{report}");
            assert_eq!(report["options"]["java_time_given"], true, "{report}");
            let traces = report["traces"].as_array().expect("traces");
            assert_eq!(traces.len(), 8, "{report}");
            for trace in traces {
                assert_eq!(trace["validation"]["result"], "valid", "{trace}");
                assert_eq!(trace["document"]["java_time"], 7, "{trace}");
                for state in trace["document"]["states"].as_array().expect("states") {
                    assert_eq!(state["values"]["x"], json!(7), "{trace}");
                }
            }
            reports.push(json!({"traces": report["traces"], "statistics": report["statistics"]}));
        }
        assert_eq!(
            reports[0], reports[1],
            "the run is the same at 1 and 4 workers"
        );
    }
}

#[test]
fn an_assumption_sees_the_run_value() {
    let dir = tempdir::Dir::new("assume");
    let file = spec(
        &dir,
        "JtAssume",
        "ASSUME JavaTime = 5\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for compat_tlc in [false, true] {
        assert_eq!(check(&file, compat_tlc, 1, Some(5))["verdict"], "success");
        let report = check(&file, compat_tlc, 1, Some(6));
        assert_eq!(report["verdict"], "assumption-failure", "{report}");
    }
}

#[test]
fn the_flag_value_is_bounded() {
    assert_eq!(dive_api::parse_java_time("0"), Some(0));
    assert_eq!(
        dive_api::parse_java_time("2147483647"),
        Some(dive_eval::JAVA_TIME_MAX)
    );
    assert_eq!(dive_api::parse_java_time("2147483648"), None);
    assert_eq!(dive_api::parse_java_time("x"), None);
}
