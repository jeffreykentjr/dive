//! Core-assisted findings.
//!
//! The compiled strategy finds that a deadlock or a second invariant is
//! violated but not its word, and finite induction needs a reachable
//! failure. Both ask Core for an exact search: exact store, one worker,
//! seed 0, fingerprint 0. Compiled searches in its request's profile, finite
//! induction in the default one.
//!
//! Ported from `scripts/symbolic/compiled.py` (`core_witness`) and
//! `finite_certificate.py` (`reachable_failure`). Those run `dive check` as a
//! child and read its JSON report; this builds the same request in process.

use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};
use std::time::Duration;

use serde_json::Value;

use dive_symbolic::{Error, Profile, StopReason};

use super::request::{Replay, Revision};
use super::validate;
use crate::check::{FileMode, check_file_in};
use crate::{BudgetSetting, CheckRequest, ExitConvention, Store};

/// Core's report of one exact search, as `dive check --exit-codes native
/// --output json` prints it, and the status it exits with.
#[derive(Clone, Debug)]
pub(super) struct CoreReport {
    /// The native exit status.
    pub(super) status: u8,
    /// The JSON report.
    pub(super) report: Value,
}

/// A Core counterexample: the verdict and its `dive-trace` document.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Finding {
    /// The verdict, such as `invariant-violation` or `deadlock`.
    pub(super) verdict: String,
    /// The trace.
    pub(super) trace: Value,
}

/// Limits for the Core search inside a symbolic check.
#[derive(Default)]
pub(super) struct SearchLimits {
    /// Time remaining in the caller, when it has a deadline.
    pub(super) time: Option<Duration>,
    /// Maximum discovery depth when confirming a particular layer.
    pub(super) depth: Option<u64>,
    /// The caller's cooperative stop flag.
    pub(super) cancel: Option<Arc<AtomicBool>>,
    /// Test observer that can anchor a stop to the actual Core search.
    #[cfg(test)]
    pub(super) observer: Option<Arc<dyn dive_core::debug::Observer>>,
}

/// Core's own time and memory limits in a search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CoreBudget {
    /// No Core limits: the compiled strategy's supervisor owns the budget,
    /// as `compiled.py` lifts Core's limits.
    Lifted,
    /// Core's default limits: finite induction's reachable failure.
    Core,
}

/// Runs Core's exact search of `revision` in `profile`, with Core's limits
/// lifted.
///
/// # Errors
///
/// The reason Core gives when it cannot load or check the model, as a
/// refusal.
#[cfg(test)]
pub(super) fn search(revision: &Revision, profile: Profile) -> Result<CoreReport, Error> {
    search_within(
        revision,
        profile,
        CoreBudget::Lifted,
        FileMode::Ordinary,
        SearchLimits::default(),
    )
}

/// Runs the exact Core check in `profile` with `budget` under its caller's
/// time and cancellation limits. The budget does not follow the profile.
fn search_within(
    revision: &Revision,
    profile: Profile,
    budget: CoreBudget,
    mode: FileMode,
    limits: SearchLimits,
) -> Result<CoreReport, Error> {
    fn core_limit<T>(budget: CoreBudget) -> BudgetSetting<T> {
        match budget {
            CoreBudget::Lifted => BudgetSetting::Unlimited,
            CoreBudget::Core => BudgetSetting::Default,
        }
    }
    let request = CheckRequest {
        file: revision.module.clone(),
        config: Some(revision.config.clone()),
        predicates: revision.predicates.clone(),
        library_paths: revision.library_paths.clone(),
        module_paths: revision.module_paths.clone(),
        no_deadlock: revision.no_deadlock,
        compat_tlc: profile == Profile::Tlc,
        store: Store::Exact,
        seed: Some(0),
        fp: Some(0),
        workers: Some(1),
        cancel: limits.cancel,
        max_depth: limits.depth,
        #[cfg(test)]
        debugger: limits.observer,
        time_limit: limits
            .time
            .map_or_else(|| core_limit(budget), BudgetSetting::Explicit),
        max_memory: core_limit(budget),
        ..CheckRequest::default()
    };
    let report = check_file_in(
        &request,
        None,
        mode,
        None,
        dive_explore::storage::InitialStates::All,
    )
    .map_err(|error| Error::refusal(error.to_string()))?;
    if request
        .cancel
        .as_ref()
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        return Err(Error::Stopped(StopReason::Canceled));
    }
    Ok(CoreReport {
        status: report.exit_code_for(ExitConvention::Native),
        report: report.to_json_with_exit_convention(ExitConvention::Native),
    })
}

/// Check whether Core's first failure is an evaluation error at the layer
/// that met the partial operator. A different failure or no trace leaves
/// the refusal intact. Initial invariant errors have no trace in TLC.
pub(super) fn reached_error(
    revision: &Revision,
    profile: Profile,
    cancel: Option<Arc<AtomicBool>>,
    layer: usize,
    print_only: bool,
) -> Result<Option<Value>, Error> {
    // An action can already have emitted a successor before it fails.
    // Limit the diagnostic to this layer and its emissions.
    let ceiling = u64::try_from(layer).unwrap_or(u64::MAX).saturating_add(1);
    let checked = search_within(
        revision,
        profile,
        CoreBudget::Core,
        if print_only {
            FileMode::SilentAssertion
        } else {
            FileMode::Ordinary
        },
        SearchLimits {
            depth: Some(ceiling),
            cancel,
            ..SearchLimits::default()
        },
    )?;
    let (verdict, trace) = counterexample(&checked.report);
    // The diagnostic's own ceiling means there was no error to confirm
    // at this layer. A real stop (including cancellation) still propagates.
    if verdict == "stopped"
        && checked.report["stopped"]["resource"] == "depth"
        && checked.report["stopped"]["limit"].as_u64() == Some(ceiling)
    {
        return Ok(None);
    }
    if matches!(verdict, "stopped" | "resource-limit") {
        return Err(Error::Stopped(StopReason::Budget(verdict.to_owned())));
    }
    internal_error(&checked.report)?;
    let tlc = &checked.report["tlc"];
    let assertion = verdict == "assertion-failure"
        && tlc["code"] == 2132
        && tlc["exit_status"] == 14
        && trace.is_some();
    if tlc["verified"] != true || (!assertion && (print_only || verdict != "evaluation-error")) {
        return Ok(None);
    }
    match trace {
        Some(word) => {
            // An action constraint is checked at the source layer, but
            // its trace includes the emitted successor, even on a loop.
            let emitted = word["ending"]["endpoint"]["site"] == "action-constraint";
            if depth(word) != layer.checked_add(usize::from(emitted)) {
                return Ok(None);
            }
            match validate::replay_value(revision, word, Replay::of(profile)) {
                Ok(()) => {}
                Err(open) if open.is_open() => return Ok(None),
                Err(rejected) => return Err(rejected.quoted()),
            }
        }
        None if layer == 1 && checked.report["tlc"]["exit_status"] == 75 => {}
        _ => return Ok(None),
    }
    Ok(Some(checked.report))
}

/// The bug in dive that Core reports, which is not a refusal of the finding.
fn internal_error(report: &Value) -> Result<(), Error> {
    if report["verdict"] != "internal-error" {
        return Ok(());
    }
    let message = report["message"].as_str().unwrap_or("internal-error");
    Err(Error::Bug(format!("Core's search failed: {message}")))
}

/// The verdict and trace Core reports.
fn counterexample(report: &Value) -> (&str, Option<&Value>) {
    let verdict = report
        .get("verdict")
        .and_then(Value::as_str)
        .unwrap_or_default();
    let trace = report
        .get("counterexample")
        .and_then(|counterexample| counterexample.get("trace"))
        .filter(|trace| !trace.is_null());
    (verdict, trace)
}

/// The number of states of `trace`.
fn depth(trace: &Value) -> Option<usize> {
    trace.get("states").and_then(Value::as_array).map(Vec::len)
}

/// `compiled.py`'s `core_witness`: the counterexample Core finds in
/// `profile`, which must be a finding the compiled search reported at the
/// same layer. `depths` gives the layer of each verdict the compiled search
/// found, `0` for one it did not. The trace is not yet validated.
///
/// # Errors
///
/// A stop when Core stopped, and an error when Core found something else.
pub(super) fn core_witness(
    revision: &Revision,
    profile: Profile,
    depths: &[(&str, usize)],
    cancel: Option<Arc<AtomicBool>>,
) -> Result<Finding, Error> {
    let checked = search_within(
        revision,
        profile,
        CoreBudget::Lifted,
        FileMode::Ordinary,
        SearchLimits {
            cancel,
            ..SearchLimits::default()
        },
    )?;
    let (verdict, trace) = counterexample(&checked.report);
    if matches!(verdict, "stopped" | "resource-limit") {
        let message = checked
            .report
            .get("message")
            .and_then(Value::as_str)
            .filter(|message| !message.is_empty())
            .unwrap_or(verdict);
        return Err(Error::Stopped(StopReason::Budget(message.to_owned())));
    }
    // Core not reading the specification is its limit, not a disagreement
    // with the compiled search.
    if verdict == "unsupported" {
        let message = checked.report.get("message").and_then(Value::as_str);
        return Err(Error::refusal(format!(
            "Core cannot replay the compiled finding: {}",
            message.unwrap_or(verdict)
        )));
    }
    // TLC stops here, before the finding: a guard or an invariant reads an
    // expression without a value, or a false `Assert`, that the compiled
    // search did not need.
    if matches!(verdict, "evaluation-error" | "assertion-failure") {
        let message = checked.report.get("message").and_then(Value::as_str);
        return Err(Error::refusal(format!(
            "the compiled search found a counterexample that Core could not confirm, because \
             Core stops with an {} first: {}",
            verdict.replace('-', " "),
            message.unwrap_or(verdict)
        )));
    }
    let layer = depths
        .iter()
        .find(|(name, _)| *name == verdict)
        .map_or(0, |(_, depth)| *depth);
    match trace {
        Some(trace) if checked.status != 0 && layer != 0 && depth(trace) == Some(layer) => {
            Ok(Finding {
                verdict: verdict.to_owned(),
                trace: trace.clone(),
            })
        }
        _ => Err(Error::Bug(format!(
            "RuntimeError: Core did not reproduce the compiled finding at its layer ({verdict})"
        ))),
    }
}

/// The first failure Core finds in `profile`, for a finding a symbolic search
/// made without reading every configured check: the verdict, the trace and
/// Core's exit status under the TLC convention.
///
/// # Errors
///
/// A stop when Core stopped, and a refusal when Core reports no trace.
pub(super) fn first_failure(
    revision: &Revision,
    profile: Profile,
    cancel: Option<Arc<AtomicBool>>,
) -> Result<(Finding, u64), Error> {
    let checked = search_within(
        revision,
        profile,
        CoreBudget::Lifted,
        FileMode::PropertyProof,
        SearchLimits {
            cancel,
            ..SearchLimits::default()
        },
    )?;
    let (verdict, trace) = counterexample(&checked.report);
    if matches!(verdict, "stopped" | "resource-limit") {
        return Err(Error::Stopped(StopReason::Budget(verdict.to_owned())));
    }
    internal_error(&checked.report)?;
    let status = checked
        .report
        .get("tlc")
        .and_then(|tlc| tlc.get("exit_status"))
        .and_then(Value::as_u64);
    match (trace, status) {
        (Some(trace), Some(status)) if status != 0 => Ok((
            Finding {
                verdict: verdict.to_owned(),
                trace: trace.clone(),
            },
            status,
        )),
        _ => Err(Error::refusal(format!(
            "Core found no trace for a reachable failure ({verdict})"
        ))),
    }
}

/// `finite_certificate.py`'s `reachable_failure`: the invariant violation or
/// deadlock Core finds from the original initial states in the default profile,
/// replayed independently in the same profile. The search stops at
/// the caller's deadline or when its cancellation flag is set.
/// `checkpoint` is asked before independent replay.
///
/// # Errors
///
/// A stop when Core stopped or `checkpoint` stops, a refusal when Core finds
/// neither or replay cannot decide its trace, and an internal error when replay
/// rejects it.
pub(super) fn reachable_failure(
    revision: &Revision,
    limits: SearchLimits,
    checkpoint: &dyn Fn() -> Result<(), Error>,
) -> Result<Finding, Error> {
    // Finite induction refuses the TLC profile, so its failure is always
    // searched and replayed in the default one.
    let checked = search_within(
        revision,
        Profile::Default,
        CoreBudget::Core,
        FileMode::Ordinary,
        limits,
    );
    checkpoint()?;
    let checked = checked?;
    let (verdict, trace) = counterexample(&checked.report);
    if verdict == "stopped" {
        let message = checked
            .report
            .get("message")
            .and_then(Value::as_str)
            .filter(|message| !message.is_empty())
            .unwrap_or("original finite search stopped");
        return Err(Error::Stopped(StopReason::Budget(message.to_owned())));
    }
    internal_error(&checked.report)?;
    let trace = match trace {
        Some(trace)
            if matches!(
                (checked.status, verdict),
                (10, "invariant-violation") | (11, "deadlock")
            ) =>
        {
            trace
        }
        _ => {
            return Err(Error::refusal(
                "no independently replayable reachable invariant failure or deadlock",
            ));
        }
    };
    validate::replay_value(revision, trace, Replay::Default)
        .map_err(|rejected| rejected.quoted())?;
    Ok(Finding {
        verdict: verdict.to_owned(),
        trace: trace.clone(),
    })
}

#[cfg(test)]
pub(super) mod tests {
    use super::super::request::{Replay, Revision};
    use super::super::validate::{FAILED, replay_value};
    use super::{SearchLimits, core_witness, reachable_failure};
    use dive_symbolic::{Error, Profile};

    type Checked = Result<(), Box<dyn std::error::Error>>;

    /// `KeyValueStore.tla` and `MCKVS.tla` from the TLA+ examples (MIT,
    /// `specifications/KeyValueStore`), and a model of them with one key, one
    /// value and two transactions.
    const KVS: [(&str, &str); 3] = [
        (
            "KeyValueStore.tla",
            include_str!("../../tests/fixtures/symbolic-kvs/KeyValueStore.tla"),
        ),
        (
            "MCKVS.tla",
            include_str!("../../tests/fixtures/symbolic-kvs/MCKVS.tla"),
        ),
        (
            "MCKVS.cfg",
            include_str!("../../tests/fixtures/symbolic-kvs/MCKVSTiny.cfg"),
        ),
    ];

    /// A rollback that keeps its write log: `TxLifecycle` fails at depth 4
    /// (open, add, roll back).
    const KEEPS_WRITES: (&str, &str) = (
        "/\\ written' = [written EXCEPT ![t] = {}]\n    /\\ missed'",
        "/\\ UNCHANGED written\n    /\\ missed'",
    );

    /// No transaction opens: the initial state deadlocks.
    const NEVER_OPENS: (&str, &str) = ("/\\ t \\notin tx\n", "/\\ t \\notin tx /\\ FALSE\n");

    /// The KVS model, with `mutant` applied once to `KeyValueStore.tla`, in
    /// a fresh folder named for `name`.
    fn kvs(name: &str, mutant: Option<(&str, &str)>) -> std::io::Result<Revision> {
        let folder =
            std::env::temp_dir().join(format!("dive-symbolic-kvs-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder)?;
        for (file, text) in KVS {
            let text = match mutant {
                Some((from, to)) if file == "KeyValueStore.tla" => {
                    if !text.contains(from) {
                        return Err(std::io::Error::other(format!("no {from} to mutate")));
                    }
                    text.replacen(from, to, 1)
                }
                _ => text.to_owned(),
            };
            std::fs::write(folder.join(file), text)?;
        }
        Ok(Revision::new(
            folder.join("MCKVS.tla"),
            folder.join("MCKVS.cfg"),
        ))
    }

    fn remove(revision: &Revision) {
        if let Some(folder) = revision.module.parent() {
            let _ = std::fs::remove_dir_all(folder);
        }
    }

    fn states(trace: &serde_json::Value) -> usize {
        trace["states"].as_array().map_or(0, Vec::len)
    }

    #[test]
    fn the_compiled_route_gets_a_witness_at_its_layer_that_replays() -> Checked {
        for profile in [Profile::Tlc, Profile::Default] {
            let replay = Replay::of(profile);
            let revision = kvs("compiled", Some(KEEPS_WRITES))?;
            let found = core_witness(
                &revision,
                profile,
                &[("invariant-violation", 4), ("deadlock", 0)],
                None,
            )?;
            assert_eq!(found.verdict, "invariant-violation");
            assert_eq!(states(&found.trace), 4);
            assert_eq!(found.trace["ending"]["name"], "TxLifecycle");
            assert_eq!(replay_value(&revision, &found.trace, replay), Ok(()));

            // Another layer than the compiled search reported is a bug.
            assert_eq!(
                core_witness(&revision, profile, &[("invariant-violation", 3)], None),
                Err(Error::Bug(
                    "RuntimeError: Core did not reproduce the compiled finding at its layer \
                     (invariant-violation)"
                        .to_owned()
                ))
            );
            remove(&revision);

            let revision = kvs("deadlock", Some(NEVER_OPENS))?;
            let found = core_witness(
                &revision,
                profile,
                &[("invariant-violation", 0), ("deadlock", 1)],
                None,
            )?;
            assert_eq!(
                (found.verdict.as_str(), states(&found.trace)),
                ("deadlock", 1)
            );
            assert_eq!(replay_value(&revision, &found.trace, replay), Ok(()));
            remove(&revision);
        }
        Ok(())
    }

    #[test]
    fn finite_induction_gets_a_validated_reachable_failure() -> Checked {
        let revision = kvs("finite", Some(KEEPS_WRITES))?;
        let found = reachable_failure(&revision, SearchLimits::default(), &|| Ok(()))?;
        assert_eq!(found.verdict, "invariant-violation");
        assert_eq!(states(&found.trace), 4);
        assert_eq!(
            replay_value(&revision, &found.trace, Replay::Default),
            Ok(())
        );
        remove(&revision);

        let revision = kvs("finite-safe", None)?;
        assert_eq!(
            reachable_failure(&revision, SearchLimits::default(), &|| Ok(())),
            Err(Error::refusal(
                "no independently replayable reachable invariant failure or deadlock"
            ))
        );
        remove(&revision);
        Ok(())
    }

    #[test]
    fn a_rejected_candidate_gives_the_validators_report() -> Checked {
        let revision = kvs("rejected", Some(KEEPS_WRITES))?;
        let mut found = reachable_failure(&revision, SearchLimits::default(), &|| Ok(()))?;
        found.trace["ending"]["name"] = "TypeInvariant".into();
        let report = replay_value(&revision, &found.trace, Replay::Default)
            .err()
            .map(|rejected| rejected.report)
            .unwrap_or_default();
        assert!(report.ends_with('\n'), "{report}");
        let report: serde_json::Value = serde_json::from_str(&report)?;
        assert_eq!(report["command"], "validate-trace");
        assert_eq!(
            format!("{FAILED}x"),
            "independent trace validation failed: x"
        );
        remove(&revision);
        Ok(())
    }
}
