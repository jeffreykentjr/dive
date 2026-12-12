//! `TLCSet("exit", TRUE)` and `TLCGet("duration")` in Core's simulation
//! (D-055): the run stops at the lowest trace that asks to exit, discards
//! it, and is then exactly the run that samples only the traces before it,
//! at any worker count. The clock only decides where the run stops.
#![allow(clippy::unwrap_used, reason = "test setup failures must fail the test")]
use std::sync::Arc;
use std::time::{Duration, Instant};

use dive_sim::{Options, Outcome, Report};
use dive_stdlib::random::RandomMode;

/// A counter that steps by one or two; `Stop` decides when to exit.
fn source(stop: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = x + 1 \\/ x' = x + 2\nStop == {stop}\nInv == x < 100\n====\n"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nCONSTRAINT Stop\nINVARIANT Inv\n";

/// Simulates `source` on Core with `duration` counting from `origin`.
fn run(source: &str, options: &Options, origin: Instant) -> Report {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(dive_eval::RECOMMENDED_STACK)
            .spawn_scoped(scope, || {
                let analysis =
                    dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
                assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
                let ir = Arc::new(dive_ir::lower(&analysis).unwrap());
                let config = dive_config::parse(CONFIG).into_config().unwrap();
                let model = dive_model::bind(ir, &config, &dive_model::BindOptions::tlc()).unwrap();
                assert!(dive_sim::preflight(&model, options).is_none());
                let budget = dive_runtime::budget::Budget::unlimited();
                let Ok(mut native) = super::super::Native::prepare(&model, &budget) else {
                    unreachable!("Core prepares the model");
                };
                native.clock_origin = Some(origin);
                let runtime = dive_sim::Runtime::new(options.clone());
                native.simulate(&model, options, &runtime, &|| false, None)
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

fn options(mode: RandomMode, workers: usize, traces: u64) -> Options {
    let mut options = Options::new(11, mode, 6, traces);
    options.workers = workers;
    options.keep_traces = dive_sim::KEEP_ALL_TRACES;
    options
}

/// The kept traces' ids and states.
fn traces(report: &Report) -> Vec<(u64, String)> {
    report
        .traces
        .iter()
        .map(|trace| (trace.id, format!("{:?}", trace.states)))
        .collect()
}

/// Stops on `stop`, then replays the traces before the stop with the
/// replay clock, at 1 and 4 workers and in both random modes.
fn stops_and_replays(stop: &str, stopping: Instant, replaying: Instant, clock: bool) {
    let source = source(stop);
    for mode in [RandomMode::Tlc, RandomMode::Dive] {
        let mut stops = Vec::new();
        for workers in [1, 4] {
            let stopped = run(&source, &options(mode, workers, 200), stopping);
            assert!(matches!(stopped.outcome, Outcome::Sampled), "{stopped:?}");
            let at = stopped
                .exit
                .unwrap_or_else(|| unreachable!("no exit: {stopped:?}"));
            assert!(at > 0, "{mode:?}: the first trace already stopped");
            assert_eq!(stopped.traces_started, at, "{mode:?} {workers}");
            assert_eq!(stopped.clock_read, clock, "{mode:?} {workers}");
            // The run is the traces before the stop, with nothing of the
            // discarded trace.
            let ids: Vec<u64> = stopped.traces.iter().map(|trace| trace.id).collect();
            assert_eq!(ids, (0..at).collect::<Vec<_>>(), "{mode:?} {workers}");
            stops.push((at, traces(&stopped), stopped.generated));

            let replay = run(&source, &options(mode, workers, at), replaying);
            assert!(matches!(replay.outcome, Outcome::Sampled), "{replay:?}");
            assert_eq!(replay.exit, None, "{mode:?} {workers}");
            assert_eq!(replay.traces_started, at);
            assert_eq!(traces(&replay), traces(&stopped), "{mode:?} {workers}");
            assert_eq!(replay.generated, stopped.generated, "{mode:?} {workers}");
        }
        assert_eq!(stops[0], stops[1], "{mode:?}: 1 and 4 workers differ");
    }
}

#[test]
fn an_exit_stops_at_the_lowest_asking_trace_and_replays_from_the_seed() {
    let now = Instant::now();
    stops_and_replays(r#"TLCSet("exit", x = 11)"#, now, now, false);
}

#[test]
fn a_clock_exit_names_the_clock_and_the_traces_before_it_replay() {
    // The stopping run's clock reads ten seconds or more; the replay's
    // reads zero, so it never exits.
    let past = Instant::now()
        .checked_sub(Duration::from_secs(10))
        .unwrap_or_else(Instant::now);
    stops_and_replays(
        r#"TLCSet("exit", TLCGet("duration") > 1 /\ x = 11)"#,
        past,
        Instant::now(),
        true,
    );
}

#[test]
fn reading_the_clock_without_an_exit_claims_no_stop() {
    let source = source(r#"TLCSet("exit", TLCGet("duration") > 100000)"#);
    for workers in [1, 4] {
        let report = run(
            &source,
            &options(RandomMode::Dive, workers, 20),
            Instant::now(),
        );
        assert!(matches!(report.outcome, Outcome::Sampled), "{report:?}");
        assert_eq!(report.exit, None);
        assert!(report.clock_read);
        assert_eq!(report.traces_started, 20);
    }
}

#[test]
fn an_exit_in_an_initial_state_stops_before_the_first_trace() {
    let report = run(
        &source(r#"TLCSet("exit", x = 0)"#),
        &options(RandomMode::Dive, 1, 20),
        Instant::now(),
    );
    assert!(matches!(report.outcome, Outcome::Sampled), "{report:?}");
    assert_eq!(report.exit, Some(0));
    assert_eq!(report.traces_started, 0);
    assert!(report.traces.is_empty());
}

#[test]
fn a_violation_before_the_exit_still_decides() {
    // Trace 0 reaches x >= 3 before any trace could reach 11.
    let source = format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = x + 1 \\/ x' = x + 2\nStop == {}\nInv == x < 3\n====\n",
        r#"TLCSet("exit", x = 9)"#
    );
    let report = run(&source, &options(RandomMode::Dive, 4, 20), Instant::now());
    assert!(
        matches!(
            report.outcome,
            Outcome::Violation {
                kind: "invariant",
                ..
            }
        ),
        "{report:?}"
    );
    assert_eq!(report.exit, None);
}

#[test]
fn every_other_register_still_refuses() {
    for stop in [
        r#"TLCGet("diameter") >= 0"#,
        r#"TLCGet("stats").diameter >= 0"#,
        r#"TLCGet("generated") >= 0"#,
        "TLCSet(1, x)",
        "TLCGet(1) = 0",
    ] {
        let report = run(
            &source(stop),
            &options(RandomMode::Dive, 1, 5),
            Instant::now(),
        );
        assert!(
            matches!(&report.outcome, Outcome::Unsupported(reason)
                if reason.contains("native finite mode TLCGet/TLCSet host access")),
            "{stop}: {report:?}"
        );
    }
}

#[test]
fn the_clock_outside_an_exit_argument_refuses_by_name() {
    for stop in [
        r#"TLCGet("duration") < 100000"#,
        r#"LET d == TLCGet("duration") IN TLCSet("exit", d > 100000)"#,
        r#"TLCSet("exit", TLCGet("duration") > 100000) /\ TLCGet("duration") >= 0"#,
    ] {
        let report = run(
            &source(stop),
            &options(RandomMode::Dive, 1, 5),
            Instant::now(),
        );
        assert!(
            matches!(&report.outcome, Outcome::Unsupported(reason)
                if reason.contains(r#"TLCGet("duration") outside the value of TLCSet("exit", _)"#)),
            "{stop}: {report:?}"
        );
    }
}

#[test]
fn an_error_after_the_clock_in_an_exit_argument_refuses() {
    let stop = r#"TLCSet("exit", TLCGet("duration") >= 0 /\ (x >= 3 => 1 \div 0 = 0) /\ x > 99)"#;
    let report = run(
        &source(stop),
        &options(RandomMode::Dive, 1, 5),
        Instant::now(),
    );
    assert!(
        matches!(&report.outcome, Outcome::Unsupported(reason)
            if reason == r#"an error inside TLCSet("exit", ...) that depends on TLCGet("duration") cannot be replayed"#),
        "{report:?}"
    );
    // Before the clock is read, the error is the spec's own.
    let stop = r#"TLCSet("exit", (x >= 3 => 1 \div 0 = 0) /\ TLCGet("duration") >= 0 /\ x > 99)"#;
    let report = run(
        &source(stop),
        &options(RandomMode::Dive, 1, 5),
        Instant::now(),
    );
    assert!(
        matches!(&report.outcome, Outcome::Unsupported(reason)
            if reason.starts_with("unverified native finite evaluation-error context")),
        "{report:?}"
    );
}

#[test]
fn output_after_the_clock_or_a_nested_exit_refuses() {
    let stop = r#"TLCSet("exit", TLCGet("duration") >= 0 /\ PrintT(x))"#;
    let report = run(
        &source(stop),
        &options(RandomMode::Dive, 1, 5),
        Instant::now(),
    );
    assert!(
        matches!(&report.outcome, Outcome::Unsupported(reason)
            if reason.contains("a draw or an output inside TLCSet")),
        "{report:?}"
    );
    let stop = r#"TLCSet("exit", TLCSet("exit", FALSE) /\ TLCGet("duration") > 100000)"#;
    let report = run(
        &source(stop),
        &options(RandomMode::Dive, 1, 5),
        Instant::now(),
    );
    assert!(
        matches!(&report.outcome, Outcome::Unsupported(reason)
            if reason.contains(r#"TLCSet("exit", _) inside the value of another"#)),
        "{report:?}"
    );
}
