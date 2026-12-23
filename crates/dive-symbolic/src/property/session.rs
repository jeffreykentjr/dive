//! The property-proof loop.
//!
//! Each revision binds the property model, computes the property's support
//! and proves the property inductive by the first route that works:
//!
//! 1. **Reuse** (a later revision): when the model has the previous
//!    revision's encoding and admission and the same projected counters,
//!    the previous closed set is certified again, skipping the obligations
//!    the previous revision discharged (`reused_obligations`).
//! 2. **A predicate file** (`--verify-predicate`): the file's set is
//!    certified, skipping the obligations an authentic closure receipt
//!    lists. Without `--write-predicate` the row is the verdict; with it a
//!    candidate that fails, or a file that cannot be read, is repaired by
//!    the closure below.
//! 3. **The property itself**, when it is inductive.
//! 4. **The projected closure** ([`super::closure`]), then its
//!    certification. A sweep that meets a violation ends the session with
//!    a counterexample candidate for the caller to replay.
//!
//! With `--write-predicate` the proved set is returned as predicate bytes,
//! with a receipt of its obligations when the caller has a proof key.
//!
//! The proved set contains `Init` and every successor of its admitted
//! states, those a `CONSTRAINT` excludes included, so it holds every state
//! Core checks. Each other configured invariant is checked on it
//! (`others`): one it implies is proved; one it does not, or whose
//! reading refuses (a partial operator that can fail there included), is
//! unchecked, and the revision ends unsupported naming it. With deadlock
//! checking on, a state of the set that satisfies the constraint and
//! enables no action leaves deadlock unchecked in the same way.
//!
//! Ported from `scripts/symbolic/property_proof.py` (`check_revisions`).

#![allow(
    clippy::mutable_key_type,
    reason = "a diagram handle hashes by its node, which never changes; the interior mutability is the manager's root table"
)]

use std::collections::BTreeSet;

use crate::bdd::{Bdd, Manager};
use crate::branches;
use crate::dialect;
use crate::error::{Error, require};
use crate::eval;
use crate::formats;
use crate::input::SymbolicInput;
use crate::model::{Assigned, Bound, Cx, Env};
use crate::ops;
use crate::predicate;
use crate::probe::{self, Probe};
use crate::pyjson::Json;
use crate::report::{Row, Status};
use crate::seal::{self, Receipt};
use crate::search;
use crate::session::{Finding, Flow, Options, Session, Step};

use super::certify::{self, Certified, Checked, Obligation};
use super::closure::{self, Closure};
use super::model::{self, Property};
use crate::witness::Trace;

/// The refusal prefix of a closed set that fails its own certification.
pub const FAILED_INDUCTION: &str = "candidate failed induction: ";

/// What a property proof carries from one revision to the next.
#[derive(Default)]
pub struct State {
    /// The last proved revision.
    previous: Option<Previous>,
    /// Why the predicate file of the next revision could not be read.
    unreadable: Option<String>,
}

impl State {
    /// Records that the caller could not read the `--verify-predicate`
    /// file of the next revision, with the reason Python's `OSError`
    /// gives. The step meets it where it would load the file: without
    /// `--write-predicate` it is the refusal, with it the candidate failed.
    /// The caller passes some bytes as
    /// [`Options::verify_predicate`] all the same.
    pub fn unreadable_predicate(&mut self, reason: String) {
        self.unreadable = Some(reason);
    }
}

/// A proved revision.
struct Previous {
    /// Its model.
    bound: Bound,
    /// Its proved set.
    states: Bdd,
    /// The obligations it discharged.
    checked: Checked,
    /// Its projected counters, by name.
    counters: Vec<String>,
}

/// The number of `actions` that are in `checked`: `len(actions & checked)`.
fn reused(actions: &[Obligation], checked: &Checked) -> usize {
    actions.iter().filter(|key| checked.contains(*key)).count()
}

/// Runs [`certify::certify`] and reports it to the probe.
fn certified(cx: &mut Cx<'_>, states: &Bdd, checked: &Checked) -> Result<Certified, Error> {
    let found = certify::certify(cx, states, checked)?;
    probe::property::certify(cx, states, checked.len(), &found)?;
    Ok(found)
}

/// What [`others`] found: the other configured invariants the proved set
/// implies, each one it does not with the reason, and the deadlock check.
struct Others {
    implied: Vec<String>,
    unchecked: Vec<(String, String)>,
    deadlock: Deadlock,
    /// The path to a reachable deadlock.
    stuck: Option<Trace>,
}

/// The deadlock check.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Deadlock {
    /// The configuration turns deadlock checking off.
    Disabled,
    /// No reachable state that satisfies the constraint disables every
    /// action.
    Proved,
    /// A reachable state satisfies the constraint and enables no action.
    Reachable,
}

impl Deadlock {
    /// The row's `deadlock` value.
    fn label(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::Proved => "proved",
            Self::Reachable => "reachable",
        }
    }
}

impl Others {
    /// Whether every other configured check is proved.
    fn complete(&self) -> bool {
        self.unchecked.is_empty() && self.deadlock != Deadlock::Reachable
    }

    /// Records the outcome in `row`. A reachable deadlock is a violation,
    /// with the trace to report; otherwise the revision's status is
    /// unsupported, with the first unchecked invariant as the reason, when
    /// any invariant is unchecked.
    fn record(self, row: &mut Row) -> (Option<Status>, Option<Trace>) {
        let first = self
            .unchecked
            .first()
            .map(|(name, reason)| format!("invariant {name} not proved: {reason}"));
        let unchecked: Vec<Json> = self
            .unchecked
            .into_iter()
            .map(|(name, reason)| {
                Json::object([("name", Json::from(name)), ("reason", Json::from(reason))])
            })
            .collect();
        row.insert("implied_invariants", self.implied)
            .insert("unchecked_invariants", Json::Array(unchecked))
            .insert("deadlock", self.deadlock.label());
        let status = first.map(|reason| {
            row.insert("reason", reason);
            Status::Unsupported
        });
        let Some(trace) = self.stuck else {
            return (status, None);
        };
        row.insert("verdict", trace.ending.verdict())
            .insert("ending", trace.ending.to_json())
            .insert("depth", trace.states.len())
            .reserve("trace_validated");
        (Some(Status::Violation), Some(trace))
    }
}

/// Each configured invariant other than `property`, read on `states`, the
/// set the proof certified, restricted to the layout's legal codes: implied
/// when no state of the set fails it. A reading that refuses, as a partial
/// operator that can fail on the set does, leaves it unchecked with the
/// refusal as the reason.
///
/// With deadlock checking on, the set's states that satisfy the constraint
/// and enable no action are possible deadlocks. None proves deadlock
/// freedom; otherwise [`closure::deadlock`] decides whether one is
/// reachable. A projected counter is never read, so the guards are exact on
/// the layout.
///
/// # Errors
///
/// A stop, or an error of the reading that is not a refusal.
fn others(
    cx: &mut Cx<'_>,
    input: &SymbolicInput,
    property: &str,
    states: &Bdd,
) -> Result<Others, Error> {
    let legal = branches::legal_codes(cx)?;
    let states = cx.manager.and(states, &legal)?;
    let mut found = Others {
        implied: Vec::new(),
        unchecked: Vec::new(),
        deadlock: Deadlock::Disabled,
        stuck: None,
    };
    for invariant in input
        .invariants
        .iter()
        .filter(|invariant| invariant.name != property)
    {
        let read = ops::narrowed(cx, &states, |cx| {
            let value = eval::eval(cx, invariant.expr, &Env::default(), &Assigned::new())?;
            dialect::boolean(cx, &value)
        });
        match read {
            Ok(holds) => {
                let fails = cx.manager.not(&holds)?;
                let shown = cx.manager.and(&states, &fails)?;
                if cx.manager.is_false(&shown) {
                    found.implied.push(invariant.name.clone());
                } else {
                    found.unchecked.push((
                        invariant.name.clone(),
                        format!("not implied by the proved set of {property}"),
                    ));
                }
            }
            Err(error) if error.is_unsupported() => {
                found
                    .unchecked
                    .push((invariant.name.clone(), error.to_string()));
            }
            Err(error) => return Err(error),
        }
    }
    if input.check_deadlock {
        let guards = search::actions(cx)?;
        let enabled = cx.manager.any(guards.iter().map(|(guard, _)| guard))?;
        let disabled = cx.manager.not(&enabled)?;
        let constraint = cx.model.constraint.clone();
        let admitted = cx.manager.and(&states, &constraint)?;
        let stuck = cx.manager.and(&admitted, &disabled)?;
        if !cx.manager.is_false(&stuck) {
            found.stuck = closure::deadlock(cx)?;
        }
        found.deadlock = if found.stuck.is_some() {
            Deadlock::Reachable
        } else {
            Deadlock::Proved
        };
    }
    Ok(found)
}

/// Proves `property` for one revision.
///
/// The row has the fields of `dive-property-proof-v1` in Python's order;
/// the caller fills `module`, `config` and `seconds`, and for a violation
/// `trace_validated` and `trace` or `trace_file` after replaying the
/// finding.
///
/// # Errors
///
/// The bind's refusals; a predicate file's refusal without
/// `--write-predicate`; [`closure::NO_WITNESS`]; `candidate failed
/// induction: <obligation>`; the admission refusal of the certification;
/// the predicate file limits; or a stop.
#[allow(
    clippy::too_many_lines,
    reason = "one loop body, branch for branch with property_proof.py's check_revisions"
)]
pub fn step(
    session: &mut Session,
    input: &SymbolicInput,
    options: &Options,
    property: &str,
    probe: &mut dyn Probe,
) -> Result<Step, Error> {
    let Session {
        limits,
        manager,
        violated,
        property: state,
        ..
    } = session;
    if manager.is_none() {
        *manager = Some(Manager::new(limits)?);
    }
    let Some(manager) = manager.as_mut() else {
        return Err(Error::Bug("the session has no manager".to_owned()));
    };
    let unreadable = state.unreadable.take();
    let layout = options.type_invariant.as_deref();
    let mut bound = model::bind_property(manager, input, layout, property, limits, probe)?;
    let dialect_state = Property::of(&bound)
        .ok_or_else(|| Error::Bug("a property proof without its dialect".to_owned()))?;
    let infer_layout = dialect_state.infer_layout();
    let mut counters = Vec::new();
    for var in dialect_state.counters() {
        let name = bound
            .model
            .names
            .get(var.index())
            .ok_or_else(|| Error::Bug("a counter is not a state variable".to_owned()))?;
        counters.push(name.clone());
    }
    counters.sort();

    let mut row = Row::new();
    row.insert("format", formats::PROPERTY_PROOF)
        .reserve("module")
        .reserve("config")
        .insert("property", property)
        .insert("projected_integers", counters.clone());
    if infer_layout {
        row.insert("layout", "inferred");
    }

    let Bound { model, dialect } = &mut bound;
    let mut cx = Cx::new(&input.ir, manager, model, &**dialect, limits, probe);
    let relevant = certify::support(&mut cx)?;
    probe::property::support(&mut cx, &relevant)?;
    row.insert("support_bits", relevant.len());
    let mut variables = BTreeSet::new();
    for (path, leaf) in cx.model.layout.iter() {
        if leaf
            .bits
            .iter()
            .any(|bit| relevant.contains(&bit.current()))
        {
            let Some(crate::pyrepr::Key::Model(name)) = path.first() else {
                return Err(Error::Bug("a layout path without its variable".to_owned()));
            };
            variables.insert(name.clone());
        }
    }
    row.insert(
        "support_variables",
        variables.into_iter().collect::<Vec<_>>(),
    );

    // The previous revision's proved set and the obligations it discharged.
    let (mut states, mut checked) = match &state.previous {
        Some(previous) => (Some(previous.states.clone()), previous.checked.clone()),
        None => (None, Checked::new()),
    };
    let compatible = match &state.previous {
        Some(previous) => {
            dialect::same_encoding_and_admission(&mut cx, &previous.bound)?
                && counters == previous.counters
        }
        None => false,
    };
    let mut actions = None;
    if compatible && let Some(previous) = &states {
        actions = certified(&mut cx, previous, &checked)?.actions;
    }
    let mut reused_obligations = 0;
    let mut publication = None;
    let mut failed = None;

    if let Some(bytes) = options.verify_predicate.as_deref() {
        let attempt = verify(
            &mut cx,
            bytes,
            unreadable,
            property,
            &counters,
            options.proof_key.as_deref(),
            &mut checked,
        );
        match attempt {
            Ok(Verified {
                candidate,
                found,
                receipt,
            }) => {
                failed = found.failed;
                actions = found.actions;
                if actions.is_some() {
                    states = Some(candidate);
                    publication = receipt;
                }
            }
            // A candidate that cannot be read or checked is repaired.
            Err(error) if error.is_unsupported() && options.write_predicate => actions = None,
            Err(error) => return Err(error),
        }
        if !options.write_predicate {
            let found = match (&actions, &states) {
                (Some(_), Some(proved)) => Some(others(&mut cx, input, property, proved)?),
                _ => None,
            };
            let proved = actions.is_some() && found.as_ref().is_none_or(Others::complete);
            row.insert(
                "proof",
                if proved {
                    "inductive-safety"
                } else {
                    "inconclusive"
                },
            )
            .insert("failed_obligation", failed)
            .insert("closure_sweeps", 0_u64)
            .insert(
                "reused_obligations",
                actions
                    .as_deref()
                    .map_or(0, |actions| reused(actions, &checked)),
            )
            .insert("transition_obligations", actions.as_ref().map(Vec::len));
            let (refused, trace) = found.map_or((None, None), |found| found.record(&mut row));
            row.reserve("seconds");
            let verdict = if actions.is_none() {
                Status::Unsupported
            } else {
                refused.unwrap_or(Status::Success)
            };
            return Ok(Step {
                row,
                finding: finding(trace, violated),
                predicate: None,
                flow: Flow::Stop(verdict),
            });
        }
    }

    if let Some(proved) = &actions {
        reused_obligations = reused(proved, &checked);
        row.insert("closure_sweeps", 0_u64);
    } else {
        let candidate = cx
            .model
            .properties
            .first()
            .map(|(_, predicate)| predicate.clone())
            .ok_or_else(|| Error::Bug("a property proof without its property".to_owned()))?;
        if options.verify_predicate.is_none() {
            actions = certified(&mut cx, &candidate, &Checked::new())?.actions;
        }
        if actions.is_some() {
            states = Some(candidate);
            row.insert("closure_sweeps", 0_u64);
        } else {
            cx.probe.stage("sweep");
            match closure::closure(&mut cx, &relevant)? {
                Closure::Closed {
                    states: closed,
                    sweeps,
                } => {
                    cx.probe.stage("result");
                    states = Some(closed);
                    row.insert("closure_sweeps", sweeps);
                }
                Closure::Violated { trace, sweeps } => {
                    row.insert("closure_sweeps", sweeps)
                        .insert("verdict", trace.ending.verdict())
                        .insert("ending", trace.ending.to_json())
                        .insert("depth", trace.states.len())
                        .reserve("trace_validated")
                        .reserve("seconds");
                    let first = !std::mem::replace(violated, true);
                    return Ok(Step {
                        row,
                        finding: Some(Finding { trace, first }),
                        predicate: None,
                        flow: Flow::Stop(Status::Violation),
                    });
                }
            }
            let closed = states
                .clone()
                .ok_or_else(|| Error::Bug("a closure without its set".to_owned()))?;
            let found = certified(&mut cx, &closed, &Checked::new())?;
            require(
                found.actions.is_some(),
                &format!(
                    "{FAILED_INDUCTION}{}",
                    found.failed.as_deref().unwrap_or_default()
                ),
            )?;
            actions = found.actions;
        }
    }

    let proved = actions.ok_or_else(|| Error::Bug("a proof without its obligations".to_owned()))?;
    let states = states.ok_or_else(|| Error::Bug("a proof without its set".to_owned()))?;
    let predicate = if options.write_predicate {
        let receipt = match publication {
            Some(receipt) => Some(receipt),
            None => for_candidate(
                &mut cx,
                &states,
                property,
                &counters,
                options.proof_key.as_deref(),
            )?,
        };
        let signed = match &receipt {
            Some(receipt) => Some(receipt.encode(positions(&cx, &proved)?)?),
            None => None,
        };
        Some(predicate::file(
            cx.manager,
            cx.model.width,
            &states,
            signed.as_ref(),
        )?)
    } else {
        None
    };
    let found = others(&mut cx, input, property, &states)?;
    let unproved = !found.complete();
    row.insert(
        "proof",
        if unproved {
            "inconclusive"
        } else {
            "inductive-safety"
        },
    )
    .insert("failed_obligation", Json::Null)
    .insert("transition_obligations", proved.len())
    .insert("reused_obligations", reused_obligations);
    let (refused, trace) = found.record(&mut row);
    row.reserve("seconds");
    state.previous = Some(Previous {
        bound,
        states,
        checked: proved.into_iter().collect(),
        counters,
    });
    Ok(Step {
        row,
        finding: finding(trace, violated),
        predicate,
        flow: refused.map_or(Flow::Continue, Flow::Stop),
    })
}

/// `trace` as the step's finding, noting whether it is the session's first.
fn finding(trace: Option<Trace>, violated: &mut bool) -> Option<Finding> {
    trace.map(|trace| Finding {
        trace,
        first: !std::mem::replace(violated, true),
    })
}

/// A predicate file read and certified.
struct Verified {
    candidate: Bdd,
    found: Certified,
    receipt: Option<Receipt>,
}

/// The `--verify-predicate` branch: loads the file, trusts the obligations
/// its receipt authentically lists (they become `checked`), and certifies
/// the file's set.
fn verify(
    cx: &mut Cx<'_>,
    bytes: &[u8],
    unreadable: Option<String>,
    property: &str,
    counters: &[String],
    key: Option<&[u8]>,
    checked: &mut Checked,
) -> Result<Verified, Error> {
    if let Some(reason) = unreadable {
        return Err(Error::refusal(reason));
    }
    let (candidate, signed) = predicate::load_signed(cx.manager, cx.model.width, bytes)?;
    let receipt = match &signed {
        Some(_) => for_candidate(cx, &candidate, property, counters, key)?,
        None => None,
    };
    *checked = match (&receipt, &signed) {
        (Some(receipt), Some(signed)) => {
            let positions = receipt.checked(signed)?;
            cx.model
                .effects
                .keys()
                .enumerate()
                .filter(|(position, _)| positions.contains(position))
                .map(|(_, key)| key.clone())
                .collect()
        }
        _ => Checked::new(),
    };
    let found = certified(cx, &candidate, checked)?;
    Ok(Verified {
        candidate,
        found,
        receipt,
    })
}

/// The positions of `actions` among the model's effects, as a receipt
/// names them.
fn positions(cx: &Cx<'_>, actions: &[Obligation]) -> Result<Vec<usize>, Error> {
    actions
        .iter()
        .map(|key| {
            cx.model
                .effects
                .position(key)
                .ok_or_else(|| Error::Bug("a proved obligation is not an effect".to_owned()))
        })
        .collect()
}

/// `obligation_receipt.for_candidate`: the receipt namespace of
/// `candidate` for this model and property, when there is a proof key. A
/// document part that has no JSON form leaves the proof without a receipt,
/// as Python's `TypeError` does.
fn for_candidate(
    cx: &mut Cx<'_>,
    candidate: &Bdd,
    property: &str,
    counters: &[String],
    key: Option<&[u8]>,
) -> Result<Option<Receipt>, Error> {
    let Some(key) = key else {
        return Ok(None);
    };
    let (Some(constants), Some(overrides)) = (
        document(&cx.model.doc.constants),
        document(&cx.model.doc.overrides),
    ) else {
        return Ok(None);
    };
    let bit_name = |manager: &Manager, bit: crate::bdd::Bit| -> Result<String, Error> {
        manager
            .name(bit.current())
            .map(str::to_owned)
            .ok_or_else(|| Error::Bug("a layout bit has no name".to_owned()))
    };
    let names = Json::Array(
        cx.model
            .names
            .iter()
            .map(|name| Json::from(name.as_str()))
            .collect(),
    );
    let mut layout = Vec::with_capacity(cx.model.layout.len());
    for (path, leaf) in cx.model.layout.iter() {
        let mut bits = Vec::with_capacity(leaf.bits.len());
        for bit in &leaf.bits {
            bits.push(Json::from(bit_name(cx.manager, *bit)?));
        }
        let choices = leaf.choices.as_ref().map_or(Json::Null, |choices| {
            Json::Array(choices.iter().map(crate::pyrepr::Key::to_json).collect())
        });
        layout.push(Json::Array(vec![
            Json::Array(path.iter().map(crate::pyrepr::Key::to_json).collect()),
            Json::Array(bits),
            choices,
        ]));
    }
    let layout = Json::Array(layout);
    let bindings = Json::Array(vec![
        constants,
        overrides,
        Json::Array(
            counters
                .iter()
                .map(|name| Json::from(name.as_str()))
                .collect(),
        ),
        Json::from(cx.model.doc.profile.as_str()),
    ]);
    let mut effects = Vec::with_capacity(cx.model.effects.len());
    for (guard, update) in cx.model.effects.keys() {
        let mut writes = Vec::with_capacity(update.len());
        for (bit, expr) in update.iter() {
            writes.push((bit_name(cx.manager, *bit)?, expr.clone()));
        }
        effects.push((guard.clone(), writes));
    }
    // The recorded partial operators join the receipt's admission: the same
    // diagram, and the same receipt, while none is recorded.
    let mut sealed_sources = cx.model.invalid_union(cx.manager)?;
    let partials: Vec<Bdd> = cx
        .model
        .invariant_partials
        .values()
        .chain(cx.model.action_partials.values())
        .cloned()
        .collect();
    for bad in &partials {
        sealed_sources = cx.manager.or(&sealed_sources, bad)?;
    }
    let model = &*cx.model;
    let closure = seal::Closure {
        names: &names,
        layout: &layout,
        bindings: &bindings,
        property,
        candidate,
        constraint: &model.constraint,
        initial: &model.initial,
        invalid_sources: &sealed_sources,
        properties: &model.properties,
        effects: &effects,
    };
    Receipt::new(key, cx.manager, &closure).map(Some)
}

/// A part of the bound document as JSON, or `None` when it has no JSON
/// form.
fn document(value: &impl serde::Serialize) -> Option<Json> {
    serde_json::to_value(value)
        .ok()
        .map(|value| crate::pyjson::from_serde(&value))
}
