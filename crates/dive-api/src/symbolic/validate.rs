//! Independent validation of a counterexample.
//!
//! No finding is reported before `dive-trace` has replayed it against the
//! source. The profile is an argument: each route passes its own
//! [`Replay`], so a route cannot inherit another's by accident.
//!
//! Ported from `scripts/symbolic/engine.py` (`validate_finding`) and the
//! `validate-trace` calls of `compiled.py`, `occupancy.py`,
//! `property_proof.py`, `finite_certificate.py` and `auto.py`. Those run
//! `dive validate-trace` as a child; this replays in process with the
//! options each call gave on its command line:
//!
//! | replay | command-line options |
//! | --- | --- |
//! | [`Replay::Tlc`] | `--compat=tlc --seed 0 --fp 0` |
//! | [`Replay::Default`] | none |
//! | [`Replay::Seeded`] | the profile, `--seed N --fp F` |
//!
//! Each route replays in the profile of its request
//! ([`Replay::of`]); finite induction refuses the TLC profile, and auto's
//! Core counterexample replays with the profile, seed and fingerprint
//! index Core reported. The cfg file is read in the replay's profile.

use serde_json::Value;

use dive_symbolic::report::Ending;
use dive_symbolic::temporal::{Property, Refuted};
use dive_symbolic::{Error, Json, Profile};

use super::request::{Replay, Revision};
use crate::trace::{Report, SpecModel, TraceDoc, TraceOptions, Validation, report_json};

/// The prefix of the refusal of the symbolic engine's route when the
/// validator rejects a candidate.
pub(super) const FAILED: &str = "independent trace validation failed: ";

/// The prefix of the refusal of a finding whose replay reads an expression
/// that has no value.
pub(super) const NO_VALUE: &str = "the search found a counterexample that independent replay could \
     not confirm, because replay stops with an evaluation error: ";

/// The prefix of the refusal of a finding that replay cannot decide.
pub(super) const UNDECIDED: &str = "the search found a counterexample that independent replay could \
     not confirm, because replay cannot decide it: ";

/// Why the validator did not accept a candidate.
#[derive(Debug, PartialEq)]
pub(super) struct Rejected {
    /// Its report, as `dive validate-trace --output json` prints it, or why
    /// the trace could not be replayed.
    pub(super) report: String,
    /// The refusal of a finding the replay neither confirms nor contradicts.
    refusal: Option<String>,
}

impl Rejected {
    /// The error of a route whose finding was rejected. The validator reads
    /// each expression in TLC's order. Where one has no value TLC stops too,
    /// so the finding is neither confirmed nor wrong. Nor is one the validator
    /// cannot decide. Both are a refusal, which `auto` answers with Core. Any
    /// other rejection is a fault of the search, worded by `bug`.
    pub(super) fn error(&self, bug: impl FnOnce(&str) -> String) -> Error {
        match &self.refusal {
            Some(reason) => Error::refusal(reason.clone()),
            None => Error::Bug(bug(&self.report)),
        }
    }

    /// Whether the replay neither confirms nor contradicts the candidate.
    pub(super) fn is_open(&self) -> bool {
        self.refusal.is_some()
    }

    /// [`Rejected::error`] of the routes that quote the report.
    pub(super) fn quoted(&self) -> Error {
        self.error(|report| format!("{FAILED}{}", tail(report)))
    }
}

/// The most characters of the validator's report a refusal quotes, as
/// `engine.py` quotes the tail of its output.
pub(super) const QUOTED: usize = 1500;

/// Replays `trace`, a `dive-trace` document, against `revision` in the
/// profile of `replay`.
///
/// ```no_run
/// use dive_api::symbolic::{self, Json, Replay, Revision};
///
/// let revision = Revision::new("Spec.tla", "Spec.cfg");
/// let trace = Json::object([("format", Json::from("dive-trace"))]);
/// if let Err(reason) = symbolic::validate_trace(&revision, &trace, Replay::Tlc) {
///     eprintln!("not a behavior of Spec: {reason}");
/// }
/// ```
///
/// # Errors
///
/// Why the trace is not a behavior of the model that ends as it says, or
/// why it could not be replayed. A rejection is the validator's JSON report
/// as `dive validate-trace --output json` prints it, newline included.
pub fn validate_trace(revision: &Revision, trace: &Json, replay: Replay) -> Result<(), String> {
    replay_value(revision, &to_value(trace)?, replay).map_err(|rejected| rejected.report)
}

/// A generated candidate. Only these may acquire labels. Validation
/// of an existing document must never replace its own claims.
pub(super) fn generated(
    revision: &Revision,
    trace: &mut Json,
    replay: Replay,
) -> Result<(), Rejected> {
    let value = to_value(trace).map_err(unread)?;
    replay_checks(revision, &value, replay, None, Some(trace))
}

/// Confirms a candidate, a counterexample that ends as `ending` if any, for every route that checks
/// temporal properties. The validator requires each property its word violates
/// by name (ADR 0126), so each name its report misses joins the word's
/// `properties`.
///
/// # Errors
///
/// A refusal when replay cannot decide the counterexample, an internal error
/// when it rejects it.
pub(super) fn complete(
    revision: &Revision,
    trace: &mut Json,
    ending: Option<&Ending>,
    replay: Replay,
) -> Result<(), Error> {
    let failed = |text: String| Error::Bug(format!("{FAILED}{}", tail(&text)));
    loop {
        let document = to_value(trace).map_err(failed)?;
        let report =
            replay_report(revision, &document, replay, None, Some(&mut *trace)).map_err(failed)?;
        let Err(text) = accepted(&report) else {
            return Ok(());
        };
        if named(trace, &report) {
            continue;
        }
        return Err(match undecided(ending, &report) {
            Some(reason) => Error::refusal(reason),
            None => rejected(revision, &document, replay, &report, text).quoted(),
        });
    }
}

/// Why replay neither confirms nor contradicts a temporal counterexample. The
/// search can decide `ENABLED` by projection where the validator, which looks
/// for a successor, cannot evaluate it. A counterexample the validator rejects
/// and a bug the evaluator reports in itself give no reason: both remain an
/// internal error.
fn undecided(ending: Option<&Ending>, report: &Report) -> Option<String> {
    let Some(Ending::Lasso { property, .. } | Ending::Stuttering { property }) = ending else {
        return None;
    };
    let reason = open(report)?;
    Some(format!(
        "the search found a counterexample to {property}, and independent trace replay cannot \
         decide it: {}",
        tail(reason)
    ))
}

/// Adds to a word's `properties` the one the validator's `report` says it
/// also violates.
fn named(trace: &mut Json, report: &Report) -> bool {
    let Validation::Invalid(failure) = &report.validation else {
        return false;
    };
    let Some(name) = failure.omitted_property().map(Json::from) else {
        return false;
    };
    let Json::Object(members) = trace else {
        return false;
    };
    match members.get_mut(&"properties".to_owned()) {
        Some(Json::Array(names)) if !names.contains(&name) => {
            names.push(name);
            true
        }
        _ => false,
    }
}

/// Whether `trace` ends as a finite refutation of a temporal property that the
/// validator does not prove. The violation then needs its infinite word, as on
/// Core (D-055).
pub(super) fn unproved_prefix(
    revision: &Revision,
    trace: &dive_symbolic::witness::Trace,
    replay: Replay,
) -> bool {
    matches!(trace.ending, Ending::BadPrefix { .. }) && {
        let mut trace = candidate(revision, trace.to_json());
        generated(revision, &mut trace, replay).is_err()
    }
}

/// [`unproved_prefix`], after which `properties` ask for the lasso of the
/// property that `trace` names. The others keep their finite prefixes.
pub(super) fn needs_lasso(
    revision: &Revision,
    trace: &dive_symbolic::witness::Trace,
    replay: Replay,
    properties: &mut [Property],
) -> bool {
    let Ending::BadPrefix { name } = &trace.ending else {
        return false;
    };
    let unproved = unproved_prefix(revision, trace, replay);
    if unproved {
        for property in properties.iter_mut().filter(|p| p.name == *name) {
            property.refuted = Refuted::Never;
        }
    }
    unproved
}

/// [`validate_trace`] against `invariant` alone, for the counterexample of
/// a proof of that one invariant: other configured invariants may fail earlier
/// on the same behavior.
pub(super) fn validate_property_trace(
    revision: &Revision,
    trace: &mut Json,
    replay: Replay,
    invariant: &str,
) -> Result<(), Rejected> {
    let value = to_value(trace).map_err(unread)?;
    replay_checks(revision, &value, replay, Some(invariant), Some(trace))
}

/// [`validate_trace`] for a trace Core produced.
pub(super) fn replay_value(
    revision: &Revision,
    trace: &Value,
    replay: Replay,
) -> Result<(), Rejected> {
    replay_checks(revision, trace, replay, None, None)
}

/// A trace that could not be replayed.
fn unread(report: String) -> Rejected {
    Rejected {
        report,
        refusal: None,
    }
}

/// Replays against every configured check, or with `only` as the sole
/// invariant.
fn replay_checks(
    revision: &Revision,
    trace: &Value,
    replay: Replay,
    only: Option<&str>,
    generated: Option<&mut Json>,
) -> Result<(), Rejected> {
    let report = replay_report(revision, trace, replay, only, generated).map_err(unread)?;
    accepted(&report).map_err(|text| rejected(revision, trace, replay, &report, text))
}

/// The rejection of `trace` that `report`, printed as `text`, gives. The
/// validator stops at the first check it cannot decide, which may come before
/// a step that is not one of the model's, so the steps of a finite word are
/// then read alone. A temporal word may stutter where `Next` does not, so its
/// steps are not.
pub(super) fn rejected(
    revision: &Revision,
    trace: &Value,
    replay: Replay,
    report: &Report,
    text: String,
) -> Rejected {
    let mut refusal = report
        .no_value()
        .map(|detail| format!("{NO_VALUE}{detail}"));
    if refusal.is_none()
        && let Some(reason) = open(report)
    {
        let mut steps = "";
        if matches!(
            trace["ending"]["kind"].as_str(),
            Some("invariant" | "property" | "deadlock")
        ) {
            let mut word = trace.clone();
            word["ending"] = serde_json::json!({"kind": "behavior"});
            steps = crate::trace::STEPS_OPEN;
            if let Ok(alone) = replay_report(revision, &word, replay, None, None) {
                match &alone.validation {
                    Validation::Valid => steps = crate::trace::STEPS_CONFIRMED,
                    Validation::Unsupported(_) if open(&alone).is_some() => {}
                    _ => {
                        return Rejected {
                            refusal: alone.no_value().map(|detail| format!("{NO_VALUE}{detail}")),
                            report: format!("{}\n", report_json(&alone)),
                        };
                    }
                }
            }
        }
        refusal = Some(format!("{UNDECIDED}{}{steps}", tail(reason)));
    }
    Rejected {
        report: text,
        refusal,
    }
}

/// Why replay neither confirms nor contradicts a trace. A trace the validator
/// rejects gives no reason, and neither does a bug the evaluator or the
/// validator reports in itself.
fn open(report: &Report) -> Option<&str> {
    let Validation::Unsupported(reason) = &report.validation else {
        return None;
    };
    report.bug().is_none().then_some(reason)
}

/// Keep the typed failure for bounded searches with skipped invariant checks.
pub(super) fn replay_report(
    revision: &Revision,
    trace: &Value,
    replay: Replay,
    only: Option<&str>,
    generated: Option<&mut Json>,
) -> Result<Report, String> {
    let options = TraceOptions {
        compat_tlc: replay.profile() == Profile::Tlc,
        run: match replay {
            Replay::Tlc => Some((0, 0)),
            Replay::Default => None,
            Replay::Seeded { seed, fp, .. } => Some((i64::from_ne_bytes(seed.to_ne_bytes()), fp)),
        },
        library_paths: revision.library_paths.clone(),
        module_paths: revision.module_paths.clone(),
        no_deadlock: revision.no_deadlock,
        predicates: revision.predicates.clone(),
        ..TraceOptions::default()
    };
    let mut document = TraceDoc::from_json(trace)?;
    // The cfg is read in the replay's profile, as the route bound it.
    let (module, config) = (&revision.module, &revision.config);
    let model = match only {
        Some(invariant) => SpecModel::load_only(module, config, &options, invariant),
        None => SpecModel::load(module, config, &options),
    }
    .map_err(|error| error.to_string())?;
    if let Some(candidate) = generated {
        // Use the same split predicates and labels as Core. The word may
        // admit more than one decomposition. Prefer declaration order.
        crate::trace::on_big_stack(|| {
            name_initial(&model, &mut document, candidate);
            label_steps(&model, &mut document, candidate);
        })
        .map_err(|e| e.to_string())?;
    }
    let report = model
        .try_validate(&document)
        .map_err(|error| error.to_string());
    #[cfg(test)]
    let report = report.map(|report| tests::broken(revision, report));
    report
}

pub(super) fn accepted(report: &Report) -> Result<(), String> {
    if matches!(report.validation, Validation::Valid) {
        Ok(())
    } else {
        Err(format!("{}\n", report_json(report)))
    }
}

/// Names the part of a property that an initial state breaks first in TLC's
/// order. Of `\A k \in S : P /\ Q` TLC checks `P` and `Q` for one `k` after the
/// other, and a search reads `P` for all of them before `Q`. Only a part of the
/// same definition takes the name, and only where the part that the search
/// named is false too: the validator rejects every other claim.
fn name_initial(spec: &SpecModel, doc: &mut TraceDoc, candidate: &mut Json) {
    use dive_eval::St;
    use dive_value::Value::Bool;

    let model = spec.model();
    let Some(dive_trace::Ending::Property(name)) = &doc.ending else {
        return;
    };
    if doc.states.len() != 1 || model.implied_inits.len() < 2 {
        return;
    }
    let Ok(trace) = dive_trace::Trace::decode(model, doc) else {
        return;
    };
    let Some(state) = trace.states.first() else {
        return;
    };
    if state.iter().any(Option::is_none) {
        return;
    }
    let state = St::state(state.clone());
    let breaks =
        |part: &dive_model::Named| matches!(model.eval(&part.pred, &state), Ok(Bool(false)));
    let Some(claimed) = model
        .implied_inits
        .iter()
        .find(|part| part.name == *name && breaks(part))
    else {
        return;
    };
    let Some(first) = model
        .implied_inits
        .iter()
        .find(|part| !matches!(model.eval(&part.pred, &state), Ok(Bool(true))))
    else {
        return;
    };
    if first.name == *name || first.pred.scope.def() != claimed.pred.scope.def() || !breaks(first) {
        return;
    }
    let first = first.name.clone();
    if let Json::Object(members) = candidate
        && let Some(Json::Object(ending)) = members.get_mut(&"ending".to_owned())
    {
        ending.insert("name".to_owned(), Json::from(first.as_str()));
        doc.ending = Some(dive_trace::Ending::Property(first));
    }
}

/// Identify split actions from the concrete states. Leave the step
/// unlabeled when no pure split predicate independently holds. A failed
/// attempt to label a step never makes an invalid transition valid.
pub(super) fn label_steps(spec: &SpecModel, doc: &mut TraceDoc, candidate: &mut Json) {
    use dive_eval::St;
    use dive_ir::Effects;

    let model = spec.model();
    if model.actions.is_empty() || doc.states.len() < 2 {
        return;
    }
    let Json::Object(fields) = candidate else {
        return;
    };
    let Some(Json::Array(states)) = fields.get_mut(&"states".to_owned()) else {
        return;
    };
    let Ok(trace) = dive_trace::Trace::decode(model, doc) else {
        return;
    };
    let ev = &model.evaluator;
    let unsafe_effects = Effects::IMPURE | Effects::LIVE_TLCGET | Effects::TEMPORAL;
    let actions: Vec<_> = model
        .actions
        .iter()
        .filter(|action| {
            !model
                .ir
                .node(action.expr())
                .effects
                .intersects(unsafe_effects)
                && !ev.impure_after_startup_in(action.expr(), &action.scope())
        })
        .collect();
    for ((pair, label), state) in trace
        .states
        .windows(2)
        .zip(doc.labels.iter_mut().skip(1))
        .zip(states.iter_mut().skip(1))
    {
        let Json::Object(fields) = state else {
            continue;
        };
        if label.is_some() || pair.iter().any(|state| state.iter().any(Option::is_none)) {
            continue;
        }
        let step = St::action(pair[0].clone(), pair[1].clone());
        let Some(action) = actions.iter().find(|action| {
            matches!(
                ev.eval_action(action, &step),
                Ok(dive_value::Value::Bool(true))
            )
        }) else {
            continue;
        };
        let name = crate::core_engine::action_name(model, action)
            .unwrap_or_else(|| action.label().to_owned());
        let location = action.label().to_owned();
        let mut info = Json::object([
            ("name", Json::from(name.as_str())),
            ("location", Json::from(location.as_str())),
        ]);
        if !action.params().is_empty()
            && let Json::Object(map) = &mut info
        {
            let ctx = ev.options().ctx;
            let params = action
                .params()
                .iter()
                .map(|(key, value)| {
                    dive_trace::value_json::to_json(value, ctx)
                        .map(|value| (key.clone(), from_value(&value)))
                })
                .collect::<Result<Vec<_>, _>>();
            if let Ok(params) = params {
                map.insert("parameters".to_owned(), Json::object(params));
            }
        }
        fields.insert("action".to_owned(), info);
        *label = Some(dive_trace::Label {
            name,
            location: Some(location),
        });
    }
}

/// The counterexample candidate a route validates: `trace` itself.
///
/// Every route passes its candidate through here just before replaying it,
/// so a unit test can forge one the validator must reject and prove that the
/// route refuses it (`tests::each_route_refuses_a_candidate_the_validator_rejects`).
#[cfg(not(test))]
pub(super) fn candidate(_revision: &Revision, trace: Json) -> Json {
    trace
}

/// The module stem whose candidates are forged under test.
#[cfg(test)]
pub(super) const FORGED: &str = "ForgedCandidate";

/// Under test, the candidate of a module named [`FORGED`] loses its last
/// state, so its ending no longer holds and the validator rejects it.
/// `ForgedLater` loses a state only on the second, longer path, and
/// `ForgedPrefix` only when its ending is a finite refutation.
/// `ForgedClaim` names the property `P` alone, whatever the search found.
/// `ForgedInitialN` replaces the first state by `x = N`.
#[cfg(test)]
pub(super) fn candidate(revision: &Revision, mut trace: Json) -> Json {
    let name = revision.module.file_stem();
    let prefix = trace
        .get("ending")
        .and_then(|ending| ending.get("kind"))
        .and_then(Json::as_str)
        == Some("bad-prefix");
    let initial = name
        .and_then(std::ffi::OsStr::to_str)
        .and_then(|name| name.strip_prefix("ForgedInitial"))
        .and_then(|value| value.parse::<u64>().ok());
    if let Json::Object(members) = &mut trace
        && let Some(value) = initial
    {
        let state = Json::object([("values", Json::object([("x", Json::from(value))]))]);
        members.insert("states".to_owned(), Json::Array(vec![state]));
    }
    if let Json::Object(members) = &mut trace
        && let Some(Json::Array(states)) = members.get_mut(&"states".to_owned())
        && (name == Some(FORGED.as_ref())
            || (name == Some("ForgedPrefix".as_ref()) && prefix)
            || (name == Some("ForgedLater".as_ref()) && states.len() > 3))
    {
        states.pop();
    }
    if name == Some("ForgedClaim".as_ref())
        && let Json::Object(members) = &mut trace
    {
        members.insert("properties".to_owned(), Json::Array(vec![Json::from("P")]));
    }
    trace
}

/// The last [`QUOTED`] characters of `text`, as Python's `text[-1500:]`.
pub(super) fn tail(text: &str) -> &str {
    let skip = text.chars().count().saturating_sub(QUOTED);
    text.char_indices()
        .nth(skip)
        .map_or("", |(start, _)| &text[start..])
}

/// `json` as a `serde_json` value.
///
/// # Errors
///
/// For an integer outside 64 bits or a float that is not finite, which no
/// trace holds.
pub(super) fn to_value(json: &Json) -> Result<Value, String> {
    Ok(match json {
        Json::Null => Value::Null,
        Json::Bool(flag) => Value::Bool(*flag),
        Json::Int(number) => {
            let text = number.to_string();
            if let Ok(small) = text.parse::<i64>() {
                Value::from(small)
            } else if let Ok(large) = text.parse::<u64>() {
                Value::from(large)
            } else {
                return Err(format!("trace integer {text} is outside 64 bits"));
            }
        }
        Json::Float(number) => serde_json::Number::from_f64(*number)
            .map(Value::Number)
            .ok_or_else(|| format!("trace number {number} is not finite"))?,
        Json::Str(text) => Value::String(text.clone()),
        Json::Array(items) => Value::Array(items.iter().map(to_value).collect::<Result<_, _>>()?),
        Json::Object(members) => Value::Object(
            members
                .iter()
                .map(|(key, value)| Ok((key.clone(), to_value(value)?)))
                .collect::<Result<_, String>>()?,
        ),
    })
}

/// `value` as the engine's JSON. Object members keep `serde_json`'s order.
pub(super) fn from_value(value: &Value) -> Json {
    dive_symbolic::pyjson::from_serde(value)
}

#[cfg(test)]
mod tests {
    #![allow(
        clippy::expect_used,
        clippy::panic,
        reason = "test code: a failed expectation is a test failure"
    )]

    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::{
        Ending, FAILED, FORGED, QUOTED, Report, Validation, from_value, open, replay_value, tail,
        to_value, undecided,
    };
    use dive_symbolic::{Error, Json, Row, Status};

    use super::super::check;
    use super::super::request::{CheckRequest, Outcome, PathReceipt, Replay, Revision, Strategy};

    /// The replay of a module named `ForgedBug` meets a bug in dive, and that
    /// of `ForgedReject` rejects the trace.
    pub(super) fn broken(revision: &Revision, mut report: Report) -> Report {
        if revision.module.file_stem() == Some("ForgedBug".as_ref()) {
            let text = "a planted bug";
            report.validation = Validation::Unsupported(text.to_owned());
            report.fault = Some(dive_trace::Fault::Bug(text.to_owned()));
        } else if revision.module.file_stem() == Some("ForgedReject".as_ref()) {
            report.validation = Validation::Invalid(dive_trace::Failure {
                state: 0,
                check: dive_trace::Check::Next,
                detail: "a planted rejection".to_owned(),
            });
            report.fault = None;
        }
        report
    }

    const MODEL: &str = r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 3
TypeOK == x \in 0..3
Safe == x # 2
====
";
    const CFG: &str = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Safe\nCHECK_DEADLOCK FALSE\n";

    const UNDECIDED: &str = r"EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y
TypeOK == x \in 0..3 /\ y \in 0..1
Done == x = 3
Act ==
  /\ y = 0
  /\ Done' = TRUE
  /\ UNCHANGED <<y>>
Q == WF_<<y, Done>>(Act)
P == <>(x # 3)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
====
";

    /// The status and row of `strategy` on `MODEL` saved as module `name`.
    fn route(name: &str, strategy: Strategy) -> (Status, Row) {
        let folder = std::env::temp_dir().join(format!(
            "dive-forged-{name}-{}-{}",
            strategy.name(),
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).expect("a test directory");
        let module = folder.join(format!("{name}.tla"));
        let config = folder.join(format!("{name}.cfg"));
        let multiple = matches!(name, "HonestLater" | "ForgedLater");
        let source = if multiple {
            MODEL.replace("Next == ", "Next == \\/ UNCHANGED x\n        ")
        } else {
            MODEL.to_owned()
        };
        std::fs::write(&module, format!("---- MODULE {name} ----\n{source}")).expect("the module");
        std::fs::write(&config, CFG).expect("the configuration");
        let mut request = CheckRequest::new(module, config, strategy);
        request.max_error = multiple.then_some(2);
        request.type_invariant = Some("TypeOK".to_owned());
        let mut printed = Vec::new();
        let outcome = check(&request, &mut |row| printed.push(row.clone()));
        let _ = std::fs::remove_dir_all(&folder);
        let Ok(Outcome::Done(status)) = outcome else {
            panic!("no row: {outcome:?}");
        };
        assert_eq!(printed.len(), 1, "{printed:?}");
        (status, printed.remove(0))
    }

    #[test]
    fn each_route_fails_on_a_candidate_the_validator_rejects() {
        let strategies = || {
            [
                Strategy::Symbolic,
                Strategy::auto(1),
                Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
            ]
        };
        for strategy in strategies() {
            let (status, row) = route("Honest", strategy);
            assert_eq!(status, Status::Violation, "{row:?}");
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::Bool(true)),
                "{row:?}"
            );
        }
        for strategy in strategies() {
            let (status, row) = route(FORGED, strategy);
            assert_eq!(status, Status::Error, "{row:?}");
            let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
            assert!(reason.starts_with(FAILED), "{row:?}");
        }
    }

    /// Where a search meets an operator without a value, Core confirms the
    /// evaluation error. A bug that replay meets there is one of dive, not the
    /// refusal of that operator (#2566). Core's own replay of `PlantedReplay`
    /// meets one.
    #[test]
    fn a_bug_in_the_replay_of_a_confirmed_error_is_an_internal_error() {
        let model = "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == 424242 > 0 /\\ x < 3 /\\ x' = x + 1\nTypeOK == x \\in 0..3\nSafe == x < 2 \\/ 1 % (x - 2) = 0\n====\n";
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
        ] {
            for (name, expected) in [
                ("HonestError", None),
                ("ForgedReject", Some("a planted rejection")),
                ("ForgedBug", Some("a planted bug")),
                ("PlantedReplay", Some("@ outside EXCEPT")),
            ] {
                let folder = std::env::temp_dir().join(format!(
                    "dive-confirmed-{name}-{}-{}",
                    strategy.name(),
                    std::process::id()
                ));
                std::fs::create_dir_all(&folder).expect("a test directory");
                let module = folder.join(format!("{name}.tla"));
                let config = folder.join(format!("{name}.cfg"));
                std::fs::write(&module, format!("---- MODULE {name} ----\n{model}"))
                    .expect("the module");
                std::fs::write(&config, CFG).expect("the configuration");
                let mut request = CheckRequest::new(module, config, strategy.clone());
                request.compat_tlc = true;
                let mut rows = Vec::new();
                let outcome =
                    check(&request, &mut |row| rows.push(row.clone())).expect("an outcome");
                let _ = std::fs::remove_dir_all(&folder);
                let at = format!("{name} {}: {outcome:?} {rows:?}", strategy.name());
                let row = rows.last().expect("a row");
                match expected {
                    None => {
                        assert_eq!(outcome, Outcome::Done(Status::Violation), "{at}");
                        assert_eq!(
                            row.get("verdict"),
                            Some(&Json::from("evaluation-error")),
                            "{at}"
                        );
                    }
                    Some(text) => {
                        assert_eq!(outcome, Outcome::Done(Status::Error), "{at}");
                        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                        assert!(reason.contains(text), "{at}");
                    }
                }
            }
        }
    }

    /// A proof of one invariant and finite induction report a bug that the
    /// replay of a reachable failure meets, or a failure it rejects.
    #[test]
    fn a_reachable_failure_that_replay_rejects_is_an_internal_error() {
        for (name, expected) in [
            ("HonestProof", Status::Violation),
            ("ForgedReject", Status::Error),
            ("ForgedBug", Status::Error),
        ] {
            let folder =
                std::env::temp_dir().join(format!("dive-reachable-{name}-{}", std::process::id()));
            std::fs::create_dir_all(&folder).expect("a test directory");
            let module = folder.join(format!("{name}.tla"));
            let config = folder.join(format!("{name}.cfg"));
            std::fs::write(&module, format!("---- MODULE {name} ----\n{MODEL}"))
                .expect("the module");
            std::fs::write(&config, CFG).expect("the configuration");
            let revision = Revision::new(module.clone(), config.clone());
            let reached = super::super::core_search::reachable_failure(
                &revision,
                super::super::core_search::SearchLimits::default(),
                &|| Ok(()),
            );
            let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
            request.mode = super::super::request::Mode::PropertyProof {
                property: "Safe".to_owned(),
            };
            let outcome = check(&request, &mut |_| {}).expect("an outcome");
            let _ = std::fs::remove_dir_all(&folder);
            assert_eq!(outcome, Outcome::Done(expected), "{name}");
            if expected == Status::Violation {
                assert!(reached.is_ok(), "{name}: {reached:?}");
            } else {
                assert!(matches!(reached, Err(Error::Bug(_))), "{name}: {reached:?}");
            }
        }
    }

    /// Checks `property` over `x = 0, 1, 2, 0, ...` in a module of this name.
    fn check_prefix(name: &str, property: &str) -> (Status, Row) {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let folder = std::env::temp_dir().join(format!(
            "dive-prefix-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&folder).expect("a test directory");
        let module = folder.join(format!("{name}.tla"));
        let config = folder.join(format!("{name}.cfg"));
        std::fs::write(
            &module,
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x\nTypeOK == x \\in 0..3\nVal == x + 1\nAct == x < 3 /\\ Val' = 4\nBad == [](x = 1 => [](x = 1))\nP == {property}\n====\n"
            ),
        )
        .expect("the module");
        std::fs::write(
            &config,
            "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY P\n",
        )
        .expect("the configuration");
        let request = CheckRequest::new(module, config, Strategy::Symbolic);
        let mut rows = Vec::new();
        let outcome = check(&request, &mut |row| rows.push(row.clone())).expect("an outcome");
        let _ = std::fs::remove_dir_all(&folder);
        let Outcome::Done(status) = outcome else {
            unreachable!("{outcome:?} {rows:?}")
        };
        assert_eq!(rows.len(), 1, "{rows:?}");
        (status, rows.remove(0))
    }

    /// A finite refutation the validator does not accept is not reported: the
    /// check goes on to the lasso, as on Core (D-055).
    #[test]
    fn an_unproved_finite_refutation_gives_way_to_a_lasso() {
        for (name, kind) in [("HonestPrefix", "bad-prefix"), ("ForgedPrefix", "lasso")] {
            let (status, row) = check_prefix(name, "Bad");
            assert_eq!(status, Status::Violation, "{row:?}");
            let ending = row.get("ending").and_then(|e| e.get("kind"));
            assert_eq!(ending, Some(&Json::from(kind)), "{row:?}");
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::Bool(true)),
                "{row:?}"
            );
        }
    }

    /// `ENABLED <<Act>>_Val` reads `x'` before it has a value, an error on the
    /// initial state, and the search decides it by projection. The error comes
    /// before the finite refutation of `Bad`, whether the validator accepts
    /// that one or a second session has to look for a lasso. TLC refuses such
    /// a formula (D-048).
    #[test]
    fn an_undefined_property_comes_before_a_finite_refutation() {
        for name in ["HonestPrefix", "ForgedPrefix"] {
            for property in [
                "Bad /\\ <>(x = 0 /\\ WF_Val(Act))",
                "Bad /\\ [](x = 0 => WF_Val(Act))",
            ] {
                let (status, row) = check_prefix(name, property);
                let at = format!("{name} {property} {row:?}");
                assert_eq!(status, Status::Violation, "{at}");
                assert_eq!(
                    row.get("verdict"),
                    Some(&Json::from("evaluation-error")),
                    "{at}"
                );
                assert!(row.get("trace").is_none(), "{at}");
            }
        }
    }

    /// `P` is undefined on `x = 0`, and `x = 1` ends the enumeration of Init. The
    /// row carries that state. A state that does not violate `Inv` or is not
    /// initial is an internal error, as is a bug in the replay. One that replay
    /// cannot evaluate, as `Inv` at `x = 2`, leaves the row without a trace.
    /// Core reports a `<>S` itself, so `P` is a shape that only the symbolic
    /// strategies report.
    #[test]
    fn the_violating_initial_state_is_carried_only_if_replay_confirms_it() {
        let folder = std::env::temp_dir().join(format!("dive-initial-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("a test directory");
        for (name, expected) in [
            ("HonestInitial", Some(true)),
            ("ForgedInitial1", Some(true)),
            ("ForgedBug", None),
            ("ForgedInitial0", None),
            ("ForgedInitial5", None),
            ("ForgedInitial2", Some(false)),
        ] {
            let module = folder.join(format!("{name}.tla"));
            let config = folder.join(format!("{name}.cfg"));
            let text = format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {{0, 1, 2}}\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nInv == x # 1 /\\ (x = 2 => 1 \\div (x - 2) = 0)\nP == (x = 0 => 1 \\div x = 0) ~> (x = 1)\n====\n"
            );
            std::fs::write(&module, text).expect("the module");
            std::fs::write(&config, "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY P\n")
                .expect("the configuration");
            for strategy in [
                Strategy::Symbolic,
                Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
                Strategy::compiled(1),
            ] {
                let route = strategy.name();
                let request = CheckRequest::new(module.clone(), config.clone(), strategy);
                let mut rows = Vec::new();
                let outcome =
                    check(&request, &mut |row| rows.push(row.clone())).expect("an outcome");
                let Outcome::Done(status) = outcome else {
                    unreachable!("{outcome:?} {rows:?}")
                };
                let row = rows.pop().expect("a row");
                let at = format!("{name} {route} {row:?}");
                let Some(carried) = expected else {
                    assert_eq!(status, Status::Error, "{at}");
                    let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                    assert!(reason.starts_with(FAILED), "{at}");
                    continue;
                };
                assert_eq!(status, Status::Violation, "{at}");
                let verdict = row.get("verdict").and_then(Json::as_str);
                assert_eq!(verdict, Some("evaluation-error"), "{at}");
                for field in ["trace", "trace_validated", "ending"] {
                    assert_eq!(row.get(field).is_some(), carried, "{field} {at}");
                }
            }
        }
        let _ = std::fs::remove_dir_all(&folder);
    }

    /// Here no initial state decides the check, so the second session's own
    /// ending stands: replay cannot evaluate `ENABLED` on its lasso.
    #[test]
    fn a_defined_start_leaves_the_second_session_its_ending() {
        let property = "Bad /\\ [](x = 0 \\/ WF_Val(Act))";
        let (status, row) = check_prefix("HonestPrefix", property);
        assert_eq!(status, Status::Violation, "{row:?}");
        let ending = row.get("ending").and_then(|e| e.get("kind"));
        assert_eq!(ending, Some(&Json::from("bad-prefix")), "{row:?}");
        let (status, row) = check_prefix("ForgedPrefix", property);
        assert_eq!(status, Status::Unsupported, "{row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
        assert!(
            reason.contains("independent trace replay cannot decide it"),
            "{row:?}"
        );
    }

    /// The status and rows of both strategies that check temporal properties.
    fn temporal(name: &str, body: &str, configuration: &str) -> [(Status, Vec<Row>); 2] {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = Strategy::symbolic_path(vec![3], None, PathReceipt::default());
        [Strategy::Symbolic, path].map(|strategy| {
            let folder = std::env::temp_dir().join(format!(
                "dive-temporal-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir_all(&folder).expect("a test directory");
            let module = folder.join(format!("{name}.tla"));
            let config = folder.join(format!("{name}.cfg"));
            std::fs::write(&module, format!("---- MODULE {name} ----\n{body}"))
                .expect("the module");
            std::fs::write(&config, configuration).expect("the configuration");
            let request = CheckRequest::new(module, config, strategy);
            let mut rows = Vec::new();
            let outcome = check(&request, &mut |row| rows.push(row.clone())).expect("an outcome");
            std::fs::remove_dir_all(&folder).expect("the test directory");
            let Outcome::Done(status) = outcome else {
                unreachable!("{outcome:?} {rows:?}")
            };
            (status, rows)
        })
    }

    /// Replay cannot decide `Q` (#2521), and `P` holds on every behavior: a
    /// search that claimed `P` is an internal error, not a refusal (#2561).
    #[test]
    fn a_false_claim_beside_an_undecided_property_is_an_error() {
        for (name, expected) in [
            ("HonestClaim", Status::Unsupported),
            ("ForgedClaim", Status::Error),
        ] {
            for properties in ["Q P", "P Q"] {
                let configuration = format!(
                    "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTIES {properties}\n\
                     CHECK_DEADLOCK FALSE\n"
                );
                for (status, rows) in temporal(name, UNDECIDED, &configuration) {
                    assert_eq!(status, expected, "{name} {properties}: {rows:?}");
                }
            }
        }
    }

    /// `P` is false on every behavior. `N` is not a Boolean at `x = 0`, so
    /// replay cannot say which properties the word violates (#2518).
    #[test]
    fn a_property_that_is_not_boolean_is_a_refusal() {
        let body = "EXTENDS Naturals\nVARIABLE x\n\
                    Init == x \\in {0, 1, 2}\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n\
                    P == <>(x = 5)\nN == []<>(IF x = 0 THEN x ELSE TRUE)\n====\n";
        for properties in ["N P", "P N"] {
            let configuration = format!("SPECIFICATION Spec\nPROPERTIES {properties}\n");
            for (status, rows) in temporal("NotBoolean", body, &configuration) {
                assert_eq!(status, Status::Unsupported, "{properties}: {rows:?}");
            }
        }
    }

    #[test]
    fn an_invalid_second_trace_rejects_the_entire_list() {
        let path = || Strategy::symbolic_path(vec![3], None, PathReceipt::default());
        let (status, row) = route("HonestLater", path());
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("counterexample_count"), Some(&Json::from(2_u64)));
        let (status, row) = route("ForgedLater", path());
        assert_eq!(status, Status::Error, "{row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
        assert!(reason.starts_with(FAILED), "{row:?}");
        assert!(row.get("counterexamples").is_none());
        assert!(row.get("trace").is_none());
    }

    #[test]
    fn only_an_undecided_temporal_replay_is_a_refusal() {
        let report = |reason: &str, notes: &[&str]| Report {
            validation: Validation::Unsupported(reason.to_owned()),
            notes: notes.iter().map(|&note| note.to_owned()).collect(),
            length: 1,
            fault: None,
        };
        let stuttering = Ending::Stuttering {
            property: "Live".to_owned(),
        };
        let lasso = Ending::Lasso {
            back_to: 0,
            property: "Live".to_owned(),
        };
        let refusal = "unsupported temporal validation: fairness ENABLED";
        for ending in [&stuttering, &lasso] {
            let reason = undecided(Some(ending), &report(refusal, &[]));
            assert!(
                reason.is_some_and(|text| text.contains("Live") && text.ends_with(refusal)),
                "{ending:?}"
            );
        }
        let invariant = Ending::Invariant {
            name: "Safe".to_owned(),
        };
        for ending in [&invariant, &Ending::Deadlock] {
            assert_eq!(
                undecided(Some(ending), &report(refusal, &[])),
                None,
                "{ending:?}"
            );
        }
        let bug = Report {
            fault: Some(dive_trace::Fault::Bug(refusal.to_owned())),
            ..report(refusal, &[])
        };
        assert_eq!(undecided(Some(&lasso), &bug), None);
        let valid = Report {
            validation: Validation::Valid,
            ..report(refusal, &[])
        };
        assert_eq!(undecided(Some(&lasso), &valid), None);
    }

    /// A specification may print dive's own words for a bug.
    #[test]
    fn a_bug_in_replay_is_not_undecided() {
        for text in [
            "the evaluator refuses: IsFiniteSet of a lazily evaluated set",
            "internal evaluator error (a bug): a slot",
            "internal error: a slot",
        ] {
            let mut report = Report {
                validation: Validation::Unsupported(text.to_owned()),
                notes: vec![text.to_owned()],
                length: 1,
                fault: None,
            };
            assert_eq!(open(&report), Some(text));
            report.fault = Some(dive_trace::Fault::Bug(text.to_owned()));
            assert_eq!(open(&report), None);
        }
    }

    #[test]
    fn replay_tells_undecided_from_rejected() {
        let folder =
            std::env::temp_dir().join(format!("dive-replay-undecided-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).expect("a test directory");
        let (module, config) = (folder.join("Undecided.tla"), folder.join("Undecided.cfg"));
        std::fs::write(
            &module,
            r"---- MODULE Undecided ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == ~IsFiniteSet({e \in Nat : e > x}) => x = 0
Sure == x < 5
====
",
        )
        .expect("the module");
        std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT Inv\n")
            .expect("the configuration");
        let revision = Revision::new(module, config);
        let replay = |revision: &Revision, name: &str, states: &[i64]| {
            let states: Vec<_> = states
                .iter()
                .map(|x| serde_json::json!({"values": {"x": x}}))
                .collect();
            let trace = serde_json::json!({
                "format": "dive-trace", "version": 1, "variables": ["x"],
                "states": states, "ending": {"kind": "invariant", "name": name}
            });
            replay_value(revision, &trace, Replay::Default).map_err(|rejected| rejected.quoted())
        };
        // `Inv` cannot be decided, and it is TRUE in the first state.
        let unsettled = [
            replay(&revision, "Inv", &[0, 1]),
            replay(&revision, "Inv", &[0]),
        ];
        let sure = Revision::new(revision.module.clone(), folder.join("Sure.cfg"));
        std::fs::write(&sure.config, "INIT Init\nNEXT Next\nINVARIANT Sure\n")
            .expect("the configuration");
        let wrong = [
            replay(&revision, "Inv", &[0, 0]),
            replay(&revision, "Other", &[0, 1]),
            replay(&sure, "Sure", &[0, 1]),
        ];
        let _ = std::fs::remove_dir_all(&folder);
        for found in unsettled {
            assert!(
                matches!(&found, Err(Error::Refusal(reason))
                    if reason.starts_with(super::UNDECIDED)
                        && reason.contains("IsFiniteSet")
                        && reason.ends_with(crate::trace::STEPS_CONFIRMED)),
                "{found:?}"
            );
        }
        for found in wrong {
            assert!(matches!(found, Err(Error::Bug(_))), "{found:?}");
        }
    }

    #[test]
    fn the_quoted_tail_counts_characters() {
        let text = format!("{}é{}", "a".repeat(10), "b".repeat(QUOTED - 1));
        assert_eq!(tail(&text), format!("é{}", "b".repeat(QUOTED - 1)));
        assert_eq!(tail("short"), "short");
    }

    #[test]
    fn json_round_trips_through_serde() {
        let value = serde_json::json!({
            "format": "dive-trace", "version": 1,
            "states": [{"values": {"x": -3, "big": u64::MAX, "f": 0.5, "s": null, "b": true}}]
        });
        assert_eq!(to_value(&from_value(&value)), Ok(value));
        assert!(to_value(&Json::Float(f64::INFINITY)).is_err());
    }
}
