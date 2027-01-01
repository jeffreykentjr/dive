//! Source-bound terminal demand order, without a queue, seen set or checker.

use crate::validate::TraceHost;
use crate::{Check, State};
use dive_eval::next::{Flow, Successor};
use dive_eval::{ErrorClass, EvalError, HostControl, St};
use dive_model::{Model, Named};
use dive_value::{ConstructionError, Value, ValueOrder};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Site {
    Init,
    Next,
    Constraint,
    ActionConstraint,
    Invariant,
    ImpliedAction,
    ImpliedInit,
    View,
}

pub(crate) enum Event {
    Error {
        site: Site,
        error: EvalError,
        candidate: Option<State>,
        /// The invariant that raised it, by its index in the model.
        invariant: Option<usize>,
    },
    Partial {
        state: State,
        expression: dive_ir::ExprId,
    },
    Failed {
        check: Check,
        detail: String,
    },
    Refused(String),
    End,
}

pub(crate) struct Driver<'a> {
    pub(crate) initial: bool,
    /// The claim is the error of a check on one generated step. Its replay
    /// covers that step alone, so invariants that hold on a state generated
    /// before the error need no history. An error of Next keeps asking for
    /// it: that history also proves that no other state ends the search first.
    pub(crate) step_error: bool,
    pub(crate) model: &'a Model,
    pub(crate) source: &'a State,
    pub(crate) level: usize,
    pub(crate) host: &'a TraceHost,
    pub(crate) control: Option<&'a dyn HostControl>,
}

impl Driver<'_> {
    // Candidate predicates observe the generated state's level. Action
    // predicates and generation observe the predecessor (zero for Init).
    fn at_site(&self, site: Site) {
        let level = match site {
            Site::Constraint | Site::Invariant | Site::ImpliedInit | Site::View => {
                self.level.saturating_add(1)
            }
            Site::Init | Site::Next | Site::ActionConstraint | Site::ImpliedAction => self.level,
        };
        self.host.set_replay_level(level);
    }

    pub(crate) fn poll(&self) -> Result<(), EvalError> {
        self.control
            .map_or(Ok(()), |c| c.check().map_err(EvalError::interrupted))
    }

    pub(crate) fn primary(&self, before_first: bool) -> Result<Event, EvalError> {
        self.primary_with_count(before_first)
            .map(|(event, _)| event)
    }

    pub(crate) fn primary_with_count(&self, before_first: bool) -> Result<(Event, u64), EvalError> {
        self.primary_history(before_first, None)
    }

    pub(crate) fn primary_history(
        &self,
        before_first: bool,
        mut history: Option<&mut History>,
    ) -> Result<(Event, u64), EvalError> {
        let mut emitted = 0u64;
        let actions = if self.initial {
            &self.model.init_actions
        } else {
            &self.model.actions
        };
        for action in actions {
            self.poll()?;
            let generation = if self.initial { Site::Init } else { Site::Next };
            self.at_site(generation);
            let mut decision = None;
            let mut stop = None;
            let mut sink = |candidate: &Successor<'_>| {
                let known_new = self.initial && emitted == 0;
                emitted = emitted.saturating_add(1);
                let result = if self.initial
                    && history.as_ref().is_some_and(|history| !history.invariant)
                    && emitted > 1
                {
                    Ok(Some(Event::Refused(
                        "the validator confirms this error only when Init generates exactly one state".into(),
                    )))
                } else {
                    self.candidate_history(
                        candidate,
                        before_first,
                        known_new,
                        None,
                        history.as_deref_mut(),
                    )
                };
                // The generator continues after a successful callback at its
                // original source level, even when Init properties used level1.
                self.at_site(generation);
                match result {
                    Ok(Some(event)) => decision = Some(event),
                    Ok(None) => return Flow::Continue,
                    Err(error) => stop = Some(error),
                }
                Flow::Stop
            };
            let outcome = if self.initial {
                self.model
                    .evaluator
                    .init_states(std::slice::from_ref(action), &mut sink)
            } else {
                self.model
                    .evaluator
                    .next_states(action, self.source, 0, &mut sink)
            };
            self.poll()?;
            if let Some(error) = stop {
                return Err(error);
            }
            // Generation checks stored identity after notifying the sink.
            // A sink decision does not certify the candidate if that check fails.
            if let Err(error) = outcome {
                return execution_error(
                    if self.initial { Site::Init } else { Site::Next },
                    error.error,
                )
                .map(|event| (event, emitted));
            }
            if let Some(event) = decision {
                return Ok((event, emitted));
            }
        }
        Ok((Event::End, emitted))
    }

    /// Reconstructs one admitted source, retaining its original value objects.
    pub(crate) fn sole_source(&self) -> Result<Result<State, Event>, EvalError> {
        let mut source = None;
        let actions = if self.initial {
            &self.model.init_actions
        } else {
            &self.model.actions
        };
        for action in actions {
            self.poll()?;
            let site = if self.initial { Site::Init } else { Site::Next };
            self.at_site(site);
            let mut decision = None;
            let mut failure = None;
            let mut sink = |candidate: &Successor<'_>| {
                let result = (|| {
                    if source.is_some() {
                        return Ok(Some(Event::Refused(
                            "the validator confirms this error only when each earlier state has exactly one successor".into(),
                        )));
                    }
                    if !candidate.complete() {
                        return Ok(Some(Event::Partial {
                            state: slots(candidate.state)?,
                            expression: candidate.action.expr(),
                        }));
                    }
                    let original = slots(candidate.state)?;
                    let mut admitted = false;
                    let event =
                        self.candidate_observed(candidate, false, true, Some(&mut admitted))?;
                    if event.is_none() {
                        if !admitted {
                            return Ok(Some(Event::Refused(
                                "a constraint excludes a state before the error".into(),
                            )));
                        }
                        source = Some(original);
                    }
                    Ok(event)
                })();
                self.at_site(site);
                match result {
                    Ok(None) => Flow::Continue,
                    Ok(Some(event)) => {
                        decision = Some(event);
                        Flow::Stop
                    }
                    Err(error) => {
                        failure = Some(error);
                        Flow::Stop
                    }
                }
            };
            let outcome = if self.initial {
                self.model
                    .evaluator
                    .init_states(std::slice::from_ref(action), &mut sink)
            } else {
                self.model
                    .evaluator
                    .next_states(action, self.source, 0, &mut sink)
            };
            self.poll()?;
            if let Some(error) = failure {
                return Err(error);
            }
            if let Err(error) = outcome {
                return execution_error(site, error.error).map(Err);
            }
            if let Some(event) = decision {
                return Ok(Err(event));
            }
        }
        Ok(source.ok_or_else(|| {
            Event::Refused("the constraints admit no state before the error".into())
        }))
    }

    /// Reconstructs the first slice's sole complete initial emission.
    pub(crate) fn initial_source(&self) -> Result<Event, EvalError> {
        let mut emitted = false;
        for action in &self.model.init_actions {
            self.poll()?;
            self.at_site(Site::Init);
            let mut decision = None;
            let mut stop = None;
            let outcome =
                self.model
                    .evaluator
                    .init_states(std::slice::from_ref(action), &mut |candidate| {
                        let result = (|| {
                            if emitted {
                                return Ok(Some(Event::Refused(
                                "the validator confirms this error only when Init generates exactly one state"
                                    .into(),
                            )));
                            }
                            emitted = true;
                            if !candidate.complete()
                                || slots(candidate.state)?.as_ref() != self.source.as_ref()
                            {
                                return Ok(Some(Event::Refused(
                                    "initial emission differs from the single concrete source"
                                        .into(),
                                )));
                            }
                            let mut admitted = false;
                            let event = self.candidate_observed(
                                candidate,
                                false,
                                true,
                                Some(&mut admitted),
                            )?;
                            if event.is_none() && !admitted {
                                return Ok(Some(Event::Refused(
                                    "initial source is excluded by its constraints".into(),
                                )));
                            }
                            Ok(event)
                        })();
                        self.at_site(Site::Init);
                        match result {
                            Ok(None) => Flow::Continue,
                            Ok(Some(event)) => {
                                decision = Some(event);
                                Flow::Stop
                            }
                            Err(error) => {
                                stop = Some(error);
                                Flow::Stop
                            }
                        }
                    });
            self.poll()?;
            if let Some(error) = stop {
                return Err(error);
            }
            if let Err(error) = outcome {
                return execution_error(Site::Init, error.error);
            }
            if let Some(event) = decision {
                return Ok(event);
            }
        }
        Ok(if emitted {
            Event::End
        } else {
            Event::Refused("Init has no complete source emission".into())
        })
    }

    /// Replays Next and candidate checks, admitting only the concrete source
    /// as a row destination. The implicit stutter therefore has the same sole
    /// destination whether Next completes or fails before a full emission.
    pub(crate) fn source_row(&self) -> Result<Event, EvalError> {
        if self.initial {
            return Ok(Event::Refused(
                "post-Next row cannot use Init generation".into(),
            ));
        }
        let mut emitted = false;
        for action in &self.model.actions {
            self.poll()?;
            self.at_site(Site::Next);
            let mut decision = None;
            let mut stop = None;
            let outcome =
                self.model
                    .evaluator
                    .next_states(action, self.source, 0, &mut |candidate| {
                        emitted = true;
                        let result = (|| {
                            let mut admitted = false;
                            if let Some(event) = self.candidate_observed(
                                candidate,
                                false,
                                false,
                                Some(&mut admitted),
                            )? {
                                return Ok(Some(event));
                            }
                            if admitted && slots(candidate.state)?.as_ref() != self.source.as_ref()
                            {
                                return Ok(Some(Event::Refused(
                            "the validator confirms this error only when the step leads back to the same state".into(),
                        )));
                            }
                            Ok(None)
                        })();
                        self.at_site(Site::Next);
                        match result {
                            Ok(None) => Flow::Continue,
                            Ok(Some(event)) => {
                                decision = Some(event);
                                Flow::Stop
                            }
                            Err(error) => {
                                stop = Some(error);
                                Flow::Stop
                            }
                        }
                    });
            self.poll()?;
            if let Some(error) = stop {
                return Err(error);
            }
            if let Err(error) = outcome {
                return execution_error(Site::Next, error.error);
            }
            if let Some(event) = decision {
                return Ok(event);
            }
        }
        if !emitted && self.model.settings.check_deadlock {
            return Ok(Event::Failed {
                check: Check::Ending,
                detail: "Next completes without a successor before temporal row checking".into(),
            });
        }
        Ok(Event::End)
    }

    /// TLC diagnostic doNext enumerates each action before checking that
    /// action's candidates. Retain only that action, with checked reservations.
    /// The runtime is the independently reconstructed primary runtime, whose
    /// own history is retained; no caller cache/seen facts enter this sequence.
    pub(crate) fn diagnostic(&self) -> Result<Event, EvalError> {
        self.diagnostic_mode(false, None)
    }

    /// The real diagnostic tool source hook, without relabeling cached values.
    pub(crate) fn diagnostic_sources(&self) -> Result<Event, EvalError> {
        self.diagnostic_mode(true, None)
    }

    pub(crate) fn diagnostic_history(&self, history: &mut History) -> Result<Event, EvalError> {
        self.diagnostic_mode(false, Some(history))
    }

    fn diagnostic_mode(
        &self,
        sources: bool,
        mut history: Option<&mut History>,
    ) -> Result<Event, EvalError> {
        for action in &self.model.actions {
            self.poll()?;
            self.at_site(Site::Next);
            let mut candidates = Vec::new();
            let mut stop = None;
            let mut capped = false;
            let mut sink = |candidate: &Successor<'_>| {
                if history.as_ref().is_some_and(|history| {
                    history.emissions.saturating_add(candidates.len()) >= 256
                }) {
                    capped = true;
                    return Flow::Stop;
                }
                if let Err(error) = self.poll().and_then(|()| {
                    candidates.try_reserve(1).map_err(|_| {
                        EvalError::resource_limit("diagnostic candidate storage unavailable")
                    })?;
                    candidates.push(slots(candidate.state)?);
                    Ok(())
                }) {
                    stop = Some(error);
                    Flow::Stop
                } else {
                    Flow::Continue
                }
            };
            let outcome = if sources {
                self.model
                    .evaluator
                    .next_states_diagnostic(action, self.source, 0, &mut sink)
            } else {
                self.model
                    .evaluator
                    .next_states(action, self.source, 0, &mut sink)
            };
            self.poll()?;
            if let Some(error) = stop {
                return Err(error);
            }
            if let Err(error) = outcome {
                return execution_error(Site::Next, error.error);
            }
            if capped {
                return Ok(Event::Refused(
                    "evaluating the error again generates more than 256 states, which is the validator's limit for an error raised by Next or by a check of a generated state".into(),
                ));
            }
            for (ordinal, state) in candidates.iter().enumerate() {
                let candidate = Successor {
                    state,
                    action,
                    ordinal: u64::try_from(ordinal)
                        .map_err(|_| EvalError::resource_limit("diagnostic ordinal unavailable"))?,
                };
                if let Some(event) =
                    self.candidate_history(&candidate, false, false, None, history.as_deref_mut())?
                {
                    return Ok(event);
                }
            }
        }
        Ok(Event::End)
    }

    fn candidate_observed(
        &self,
        candidate: &Successor<'_>,
        before_first: bool,
        known_new: bool,
        admission: Option<&mut bool>,
    ) -> Result<Option<Event>, EvalError> {
        self.candidate_history(candidate, before_first, known_new, admission, None)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one ordered candidate operation retains its admission and check priority"
    )]
    fn candidate_history(
        &self,
        candidate: &Successor<'_>,
        before_first: bool,
        known_new: bool,
        admission: Option<&mut bool>,
        mut history: Option<&mut History>,
    ) -> Result<Option<Event>, EvalError> {
        self.poll()?;
        if let Some(history) = history.as_deref_mut() {
            history.emissions += 1;
            if history.emissions > 256 {
                return Ok(Some(Event::Refused(
                    "the search generates more than 256 states before the error, which is the validator's limit for an error raised by Next or by a check of a generated state".into(),
                )));
            }
            let mut work = 0;
            if candidate.state.len() > 64
                || candidate.complete()
                    && candidate.state.iter().any(|value| {
                        !value.as_ref().is_some_and(|value| {
                            if history.invariant || history.next {
                                closed_value(value, 0, &mut work)
                            } else {
                                matches!(
                                    value,
                                    Value::Bool(_)
                                        | Value::Int(_)
                                        | Value::Str(_)
                                        | Value::Model(_)
                                )
                            }
                        })
                    })
            {
                return Ok(Some(Event::Refused(
                    "the validator confirms this error only when the variables hold numbers, strings, Booleans or model values, or for an invariant also small tuples, records, sets of integers or functions".into(),
                )));
            }
        }
        if before_first {
            return Ok(Some(Event::Refused(
                "Next generates another state before it raises the error, and the validator confirms an error of Next only when it comes first".into(),
            )));
        }
        if !candidate.complete() {
            return Ok(Some(Event::Partial {
                state: slots(candidate.state)?,
                expression: candidate.action.expr(),
            }));
        }
        let state = slots(candidate.state)?;
        let here = St::state(state.clone());
        let step = St::action(self.source.clone(), state);
        self.at_site(Site::Constraint);
        let mut inside = true;
        for constraint in &self.model.constraints {
            match self.holds(constraint, &here, Site::Constraint)? {
                Ok(true) => {}
                Ok(false) => {
                    inside = false;
                    break;
                }
                Err(event) => return Ok(Some(with_candidate(event, candidate.state)?)),
            }
        }
        if inside && !self.initial {
            self.at_site(Site::ActionConstraint);
            for constraint in &self.model.action_constraints {
                match self.holds(constraint, &step, Site::ActionConstraint)? {
                    Ok(true) => {}
                    Ok(false) => {
                        inside = false;
                        break;
                    }
                    Err(event) => return Ok(Some(with_candidate(event, candidate.state)?)),
                }
            }
        }
        let check_invariants = if inside {
            if let Some(history) = history {
                let key = match self.key(candidate.state, history.next)? {
                    Ok(key) => key,
                    Err(event) => return Ok(Some(with_candidate(event, candidate.state)?)),
                };
                match history.admit(key, candidate.state, self.level.saturating_add(1))? {
                    Ok(new) => new,
                    Err(event) => return Ok(Some(event)),
                }
            } else {
                // A state whose identity TLA+ leaves open (ADR 0172 rule 1)
                // is never stored: successor generation raises its
                // `unspecified-value` at the assignment once this candidate
                // is emitted, which is the error replay compares.
                if self
                    .model
                    .evaluator
                    .require_state_identity(candidate.state)
                    .is_err()
                {
                    return Ok(None);
                }
                if let Some(event) = self.fingerprint(candidate.state)? {
                    return Ok(Some(event));
                }
                if !known_new
                    && (!self.model.invariants.is_empty()
                        || self.initial && !self.model.implied_inits.is_empty())
                    && !(self.step_error && self.invariants_hold(&here)?)
                {
                    self.host
                        .needs_history
                        .store(true, std::sync::atomic::Ordering::Relaxed);
                    return Ok(Some(Event::Refused("whether the search had already found a state generated before the error is not known, so the validator cannot tell whether its invariants were checked first".into())));
                }
                known_new
            }
        } else {
            true
        };
        self.at_site(Site::Invariant);
        if check_invariants {
            // Excluded candidates are always checked, with no dedup decision.
            for invariant in &self.model.invariants {
                match self.holds(invariant, &here, Site::Invariant)? {
                    Ok(true) => {}
                    Ok(false) => {
                        return Ok(Some(Event::Failed {
                            check: Check::Invariant,
                            detail: format!(
                                "earlier excluded candidate violates {}",
                                invariant.name
                            ),
                        }));
                    }
                    Err(event) => return Ok(Some(with_candidate(event, candidate.state)?)),
                }
            }
        }
        self.at_site(if self.initial {
            Site::ImpliedInit
        } else {
            Site::ImpliedAction
        });
        let properties = if self.initial {
            &self.model.implied_inits
        } else {
            &self.model.implied_actions
        };
        for property in properties {
            let (context, site, check) = if self.initial {
                (&here, Site::ImpliedInit, Check::ImpliedInit)
            } else {
                (&step, Site::ImpliedAction, Check::ImpliedAction)
            };
            match self.holds(property, context, site)? {
                Ok(true) => {}
                Ok(false) => {
                    return Ok(Some(Event::Failed {
                        check,
                        detail: format!("earlier candidate violates {}", property.name),
                    }));
                }
                Err(event) => return Ok(Some(with_candidate(event, candidate.state)?)),
            }
        }
        if let Some(admission) = admission {
            *admission = inside;
        }
        Ok(None)
    }

    /// Whether every invariant is TRUE on the generated state `here`, whenever
    /// it is evaluated. The search checks the invariants of a new state only;
    /// if they all hold, the next event is the same for a new state and for
    /// one found before.
    fn invariants_hold(&self, here: &St) -> Result<bool, EvalError> {
        use dive_ir::Effects;
        let varies = Effects::LIVE_TLCGET.union(Effects::READS_LEVEL);
        self.at_site(Site::Invariant);
        for invariant in &self.model.invariants {
            let pred = &invariant.pred;
            if self.model.ir.node(pred.expr).effects.intersects(varies)
                || crate::silent::acts(self.model, pred.expr)
                || self.model.evaluator.scope_has_effects(&pred.scope)
                || !matches!(self.holds(invariant, here, Site::Invariant)?, Ok(true))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn holds(
        &self,
        named: &Named,
        state: &St,
        site: Site,
    ) -> Result<Result<bool, Event>, EvalError> {
        self.poll()?;
        match self.model.eval_boolean(&named.pred, state) {
            Ok(value) => Ok(Ok(value)),
            Err(error) => execution_error(site, error).map(|mut event| {
                if let Event::Error { invariant, .. } = &mut event {
                    *invariant = self
                        .model
                        .invariants
                        .iter()
                        .position(|other| std::ptr::eq(other, named));
                }
                Err(event)
            }),
        }
    }

    fn key(
        &self,
        state: &[Option<Value>],
        pure_next: bool,
    ) -> Result<Result<Key, Event>, EvalError> {
        use dive_value::fp64::Fingerprinter;
        self.poll()?;
        let concrete = state
            .iter()
            .map(|v| {
                v.clone()
                    .ok_or_else(|| EvalError::bug("complete scalar key lacks a value"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let ctx = self.model.evaluator.options().ctx;
        let values = if let Some(view) = &self.model.view {
            if let Err(error) = dive_model::symmetry::Reduction::normalize_concrete(&concrete, ctx)
            {
                return Ok(Err(Event::Refused(format!(
                    "a state before the error cannot be stored: {error}"
                ))));
            }
            self.at_site(Site::View);
            let value = match self.model.eval(&view.pred, &St::state(Arc::from(state))) {
                Ok(value) => value,
                Err(error) => return execution_error(Site::View, error).map(Err),
            };
            let mut work = 0;
            if !scalar_tuple(&value, 0, &mut work) {
                return Ok(Err(Event::Refused(
                    "the validator confirms this error only when VIEW gives a number, string, Boolean, model value or small tuple of them".into(),
                )));
            }
            vec![value]
        } else if ctx.order == ValueOrder::Tlc {
            self.model
                .ir
                .tlc_var_order()
                .iter()
                .map(|var| concrete[var.index()].clone())
                .collect()
        } else {
            concrete
        };
        // All values are scalars or bounded, materialized fields.
        // The ordinary value helper therefore has no lazy or unbounded traversal.
        let indices = if let Some(config) = self
            .host
            .run_config
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_ref()
        {
            let polynomial = u64::from_ne_bytes(config.fingerprint.to_ne_bytes());
            let Some(index) = dive_value::fp64::POLYS
                .iter()
                .position(|candidate| *candidate == polynomial)
            else {
                return Ok(Err(Event::Refused(
                    "the validator does not support the run's fingerprint function".into(),
                )));
            };
            index..index + 1
        } else if pure_next {
            // Without run metadata this pure replay must reach the same
            // admission decision for every supported polynomial.
            0..dive_value::fp64::POLYS.len()
        } else {
            return Ok(Err(Event::Refused(
                "the validator needs the run's fingerprint function (`--fp`) to confirm this error"
                    .into(),
            )));
        };
        let mut fingerprints = Vec::new();
        fingerprints
            .try_reserve_exact(indices.len())
            .map_err(|_| EvalError::resource_limit("ordered fingerprint storage unavailable"))?;
        for index in indices {
            self.poll()?;
            let fingerprint = dive_value::fp64::TlcFingerprint::new(index)
                .ok_or_else(|| EvalError::bug("fingerprint polynomial missing"))?;
            fingerprints.push(fingerprint.fingerprint_state(&values, ctx)?);
        }
        self.poll()?;
        Ok(Ok(Key {
            values,
            fingerprints,
        }))
    }

    fn fingerprint(&self, state: &[Option<Value>]) -> Result<Option<Event>, EvalError> {
        let fingerprint = dive_value::fp64::TlcFingerprint::new(0)
            .ok_or_else(|| EvalError::bug("fingerprint polynomial zero missing"))?;
        let mut interrupted = None;
        let mut proceed = || match self.poll() {
            Ok(()) => true,
            Err(error) => {
                interrupted = Some(error);
                false
            }
        };
        let order: Vec<_> = if self.model.evaluator.options().ctx.order == ValueOrder::Tlc {
            self.model
                .ir
                .tlc_var_order()
                .iter()
                .map(|var| var.index())
                .collect()
        } else {
            (0..state.len()).collect()
        };
        for index in order {
            let Some(Some(value)) = state.get(index) else {
                return Err(EvalError::bug("complete candidate variable missing"));
            };
            match fingerprint.fingerprint_materialized_controlled(
                value,
                self.model.evaluator.options().ctx,
                &mut proceed,
            ) {
                Ok(_) => {}
                Err(ConstructionError::Interrupted) => {
                    return Err(interrupted.take().unwrap_or_else(|| {
                        EvalError::bug("missing fingerprint control transport")
                    }));
                }
                Err(ConstructionError::Allocation) => {
                    return Err(EvalError::resource_limit(
                        "ordered fingerprint scratch unavailable",
                    ));
                }
                Err(ConstructionError::Value(error)) => {
                    return Ok(Some(Event::Refused(error.to_string())));
                }
            }
        }
        Ok(None)
    }
}

fn slots(values: &[Option<Value>]) -> Result<State, EvalError> {
    let mut owned = Vec::new();
    owned
        .try_reserve_exact(values.len())
        .map_err(|_| EvalError::resource_limit("terminal candidate bindings unavailable"))?;
    owned.extend_from_slice(values);
    Ok(Arc::from(owned))
}

fn execution_error(site: Site, error: EvalError) -> Result<Event, EvalError> {
    match error.class() {
        ErrorClass::Eval => Ok(Event::Error {
            site,
            error,
            candidate: None,
            invariant: None,
        }),
        ErrorClass::Unsupported => Ok(Event::Refused(error.to_string())),
        _ => Err(error),
    }
}

fn with_candidate(event: Event, values: &[Option<Value>]) -> Result<Event, EvalError> {
    Ok(match event {
        Event::Error {
            site,
            error,
            invariant,
            ..
        } => Event::Error {
            site,
            error,
            invariant,
            candidate: Some(slots(values)?),
        },
        other => other,
    })
}

// This is a bounded history of independently executed source rows,
// never a checker queue or caller-supplied global seen set.
#[derive(Default)]
pub(crate) struct History {
    pub(crate) invariant: bool,
    pub(crate) next: bool,
    keys: Vec<Key>,
    pub(crate) admitted: Vec<State>,
    pub(crate) levels: Vec<usize>,
    emissions: usize,
}
struct Key {
    values: Vec<Value>,
    fingerprints: Vec<u64>,
}
impl History {
    fn admit(
        &mut self,
        key: Key,
        state: &[Option<Value>],
        level: usize,
    ) -> Result<Result<bool, Event>, EvalError> {
        for old in &self.keys {
            if old.values == key.values {
                if self.next && old.fingerprints != key.fingerprints {
                    return Ok(Err(Event::Refused(
                        "a state before the error has two different fingerprints".into(),
                    )));
                }
                return Ok(Ok(false));
            }
            if old.fingerprints.len() != key.fingerprints.len()
                || old
                    .fingerprints
                    .iter()
                    .zip(&key.fingerprints)
                    .any(|(a, b)| a == b)
            {
                return Ok(Err(Event::Refused(
                    "two states before the error have the same fingerprint".into(),
                )));
            }
        }
        if self.keys.len() >= 64 {
            return Ok(Err(Event::Refused(
                "the search finds more than 64 distinct states before the error, which is the validator's limit for this kind of error".into(),
            )));
        }
        self.keys
            .try_reserve(1)
            .map_err(|_| EvalError::resource_limit("ordered key storage unavailable"))?;
        self.admitted
            .try_reserve(1)
            .map_err(|_| EvalError::resource_limit("ordered source storage unavailable"))?;
        self.levels
            .try_reserve(1)
            .map_err(|_| EvalError::resource_limit("ordered level storage unavailable"))?;
        self.admitted.push(slots(state)?);
        self.levels.push(level);
        self.keys.push(key);
        Ok(Ok(true))
    }
}
fn scalar_tuple(value: &Value, depth: usize, work: &mut usize) -> bool {
    *work += 1;
    if depth > 8 || *work > 64 {
        return false;
    }
    match value {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Fcn(function) => function.as_tuple().is_some_and(|values| {
            values
                .iter()
                .all(|value| scalar_tuple(value, depth + 1, work))
        }),
        _ => false,
    }
}

/// A materialized invariant state field the ledger keys exactly: a scalar, or
/// a tuple, record or function whose domain is scalars of one kind and whose
/// values are again such fields, nested at most eight deep. Every value counts
/// against the state's 64 nodes, and so does each domain element of a function
/// that is neither a tuple nor a record. For explicit integer sets we charge
/// every stored member, including duplicates. Checking the storage first
/// never enumerates a provider or forces a nested set. Equality and the key
/// operation on these integers are total in both profiles.
fn closed_value(value: &Value, depth: usize, work: &mut usize) -> bool {
    *work += 1;
    if depth > 8 || *work > 64 {
        return false;
    }
    match value {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Set(set) => set.stored_elements().is_some_and(|members| {
            members.iter().all(|member| {
                matches!(member, Value::Int(_)) && closed_value(member, depth + 1, work)
            })
        }),
        Value::Fcn(function) => {
            if let Some(values) = function.as_tuple() {
                values
                    .iter()
                    .all(|value| closed_value(value, depth + 1, work))
            } else if let Some(fields) = function.as_record() {
                fields
                    .iter()
                    .all(|(_, value)| closed_value(value, depth + 1, work))
            } else {
                let mut kind = None;
                function.iter().all(|(key, value)| {
                    *work += 1;
                    let this = match key {
                        Value::Bool(_) => 0u8,
                        Value::Int(_) => 1,
                        Value::Str(_) => 2,
                        Value::Model(_) => 3,
                        _ => return false,
                    };
                    *kind.get_or_insert(this) == this
                        && *work <= 64
                        && closed_value(value, depth + 1, work)
                })
            }
        }
        Value::BigInt(_) => false,
    }
}

#[cfg(test)]
mod history_controls {
    use super::*;
    use dive_value::{Ctx, Interner};

    fn closed(value: &Value) -> bool {
        closed_value(value, 0, &mut 0)
    }

    #[test]
    fn invariant_fields_admit_bounded_tuples_records_and_scalar_domain_functions()
    -> Result<(), dive_value::ValueError> {
        let ctx = Ctx::dive();
        let names = Interner::new();
        let function = Value::fcn(
            vec![
                (Value::Int(0), Value::Int(0)),
                (Value::Int(1), Value::Int(0)),
            ],
            ctx,
        )?;
        let sequence = Value::tuple(vec![Value::Int(0), Value::Int(0)]);
        let nested = Value::fcn(
            vec![
                (Value::Int(0), function.clone()),
                (Value::Int(1), function.clone()),
            ],
            ctx,
        )?;
        let record = Value::record(
            vec![
                (names.intern("a"), sequence.clone()),
                (names.intern("f"), nested.clone()),
            ],
            ctx,
        )?;
        for value in [&function, &sequence, &nested, &record] {
            assert!(closed(value), "{value:?}");
        }
        // A nested set, a tuple-valued domain and a field past 64 nodes stay refused.
        let set = Value::set(vec![Value::set(vec![Value::Int(0)], ctx)?], ctx)?;
        let tupled = Value::fcn(vec![(sequence.clone(), Value::Int(0))], ctx)?;
        let wide = Value::tuple((0..64).map(Value::Int).collect());
        for value in [&set, &tupled, &wide] {
            assert!(!closed(value), "{value:?}");
        }
        Ok(())
    }

    #[test]
    fn only_bounded_explicit_integer_sets_enter_an_invariant_key()
    -> Result<(), dive_value::ValueError> {
        use dive_value::Int;
        let ctx = Ctx::dive();
        let raw = Value::set_raw(vec![Value::Int(1), Value::Int(0), Value::Int(1)], ctx);
        assert!(closed(&raw));
        assert!(raw.as_set().is_some_and(|set| !set.has_cached_elements()));
        assert!(closed(&Value::set((0..63).map(Value::Int).collect(), ctx)?));
        assert!(!closed(&Value::set_raw(vec![Value::Int(0); 64], ctx)));
        assert!(!closed(&Value::set_raw(
            vec![Value::Int(0), Value::Bool(false)],
            ctx
        )));
        assert!(!closed(&Value::interval(Int::Small(0), Int::Small(1), ctx)));
        Ok(())
    }

    #[test]
    fn every_polynomial_must_agree_on_admission() -> Result<(), EvalError> {
        let mut history = History {
            next: true,
            ..History::default()
        };
        let key = |n, fingerprints| Key {
            values: vec![Value::Int(n)],
            fingerprints,
        };
        let zero = [Some(Value::Int(0))];
        let one = [Some(Value::Int(1))];
        assert!(matches!(
            history.admit(key(0, vec![7, 17]), &zero, 1)?,
            Ok(true)
        ));
        assert!(matches!(
            history.admit(key(1, vec![8, 17]), &one, 2)?,
            Err(Event::Refused(_))
        ));
        assert!(matches!(
            history.admit(key(0, vec![7, 18]), &zero, 1)?,
            Err(Event::Refused(_))
        ));
        assert!(matches!(
            history.admit(key(0, vec![7, 17]), &zero, 1)?,
            Ok(false)
        ));
        assert!(matches!(
            history.admit(key(1, vec![8, 18]), &one, 2)?,
            Ok(true)
        ));
        assert_eq!(history.admitted.len(), 2);
        Ok(())
    }

    #[test]
    fn equal_fingerprints_cannot_merge_distinct_keys() -> Result<(), EvalError> {
        let mut history = History::default();
        assert!(matches!(
            history.admit(
                Key {
                    values: vec![Value::Int(0)],
                    fingerprints: vec![17]
                },
                &[Some(Value::Int(0))],
                1
            )?,
            Ok(true)
        ));
        assert!(
            matches!(history.admit(Key { values: vec![Value::Int(1)], fingerprints: vec![17] }, &[Some(Value::Int(1))], 1)?, Err(Event::Refused(reason)) if reason.contains("same fingerprint"))
        );
        assert_eq!(history.admitted.len(), 1);
        Ok(())
    }
}
