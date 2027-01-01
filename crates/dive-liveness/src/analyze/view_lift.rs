//! A `VIEW` quotient's accepting word as a concrete behavior (issue #1695).
//!
//! The product finds its word on class representatives and labels each edge
//! by the representative's own original step (`crate::view`), so two steps
//! into one class may differ on a temporal action. Starting from the initial
//! representative, each step here takes a successor of the current concrete
//! state (or the state itself, a stutter) that lands in the original step's
//! class and agrees with it on every action atom of every property; the
//! certificate makes every member of a class have such a step. The loop closes
//! on such a successor of the last state: the loop's first state itself, or
//! another state of its class, which the trace then lists after the loop.
//!
//! Under a `VIEW` certified by shifting ([`crate::view::shift`]) a class
//! holds states `σ_q(r)` that need not share the `VIEW` of their
//! successors' classes, so a step is not matched by `VIEW`. The step from
//! the lifted state `x = σ_q(r)` that matches the representative's step
//! `a = σ_c(r)` to `σ_c(t)` is `σ_q(t)`: the original with the
//! representative's prefix `c` replaced by `x`'s prefix `q`. The certificate
//! proves it is a successor of `x` with the same action atoms.
//!
//! The lifted behavior has the word's labels at every position, so the
//! properties are attributed on it, and independent validation checks it.

use dive_eval::St;
use dive_eval::next::{Flow, StateVals};
use dive_model::Model;

use super::{AnalysisError, EvaluationErrors, PreparedProperty, StateContext, atom};
use crate::formula::AtomKind;
use crate::view::shift::{self, Shifted};

/// A word lifted from class representatives to actual states.
pub(super) struct Lifted {
    /// Actual states, one per word position.
    pub(super) states: Vec<StateVals>,
    /// The successor the last state steps to, when it is not the loop's first
    /// state but another state of its class.
    pub(super) closing: Option<StateVals>,
}

/// Lifts the representatives `reps`, whose step `i` goes to the actual
/// original `afters[i]` (the representative itself for a stutter) and whose
/// last step closes on `reps[back_to]`'s class. `shifted` names the
/// variable of a `VIEW` certified by shifting.
pub(super) fn lift(
    model: &Model,
    (plans, target): (&[PreparedProperty], &str),
    reps: &[StateVals],
    afters: &[StateVals],
    back_to: usize,
    shifted: Option<Shifted>,
    evaluation: (
        &dive_runtime::budget::EvaluationControl,
        &mut EvaluationErrors,
    ),
) -> Result<Lifted, AnalysisError> {
    let (control, errors) = evaluation;
    if reps.is_empty() || reps.len() != afters.len() || back_to >= reps.len() {
        return Err(AnalysisError::Inconsistent("VIEW word layout"));
    }
    let mut lifter = Lifter {
        model,
        plans,
        target,
        shifted,
        control,
        errors,
    };
    let mut states: Vec<StateVals> = Vec::new();
    states
        .try_reserve_exact(reps.len())
        .map_err(|_| AnalysisError::Limit("word allocation"))?;
    states.push(reps[0].clone());
    let mut closing = None;
    for (i, (rep, after)) in reps.iter().zip(afters).enumerate() {
        if crate::budget::exhausted() {
            return Err(AnalysisError::Limit(crate::budget::EXHAUSTED));
        }
        let from = states
            .last()
            .cloned()
            .ok_or(AnalysisError::Inconsistent("VIEW word layout"))?;
        // The last step closes the loop: on the loop's first state itself
        // when an actual step there matches, so the lasso stays concrete.
        let prefer = (i + 1 == reps.len()).then(|| states[back_to].clone());
        let next = lifter.step(&from, rep, after, prefer.as_ref())?;
        if i + 1 < reps.len() {
            states.push(next);
        } else if next != states[back_to] {
            closing = Some(next);
        }
    }
    Ok(Lifted { states, closing })
}

struct Lifter<'a> {
    model: &'a Model,
    plans: &'a [PreparedProperty],
    /// The violated property, whose action atoms the lifted steps keep.
    target: &'a str,
    shifted: Option<Shifted>,
    control: &'a dive_runtime::budget::EvaluationControl,
    errors: &'a mut EvaluationErrors,
}

impl Lifter<'_> {
    /// A step of `from` matching the original step `rep` to `after`:
    /// `prefer` when it is such a step, then the original itself when `from`
    /// is `rep`, otherwise the first candidate, in generation order with the
    /// stutter last, with `after`'s `VIEW` and action atoms.
    fn step(
        &mut self,
        from: &StateVals,
        rep: &StateVals,
        after: &StateVals,
        prefer: Option<&StateVals>,
    ) -> Result<StateVals, AnalysisError> {
        if from == rep && prefer.is_none_or(|p| p == after) {
            return Ok(after.clone());
        }
        if let Some(shifted) = self.shifted {
            return self.shifted_step(shifted, from, rep, after);
        }
        let want_view = self.view(after)?;
        let want_atoms = self.action_atoms(rep, after)?;
        // `prefer` first, then the original, then the rest in order.
        let mut candidates = self.candidates(from)?;
        let original = (from == rep).then_some(after);
        for first in [original, prefer].into_iter().flatten() {
            if let Some(at) = candidates.iter().position(|c| c == first) {
                let state = candidates.remove(at);
                candidates.insert(0, state);
            }
        }
        for candidate in candidates {
            if crate::budget::exhausted() {
                return Err(AnalysisError::Limit(crate::budget::EXHAUSTED));
            }
            let view = self.view(&candidate)?;
            if !self
                .model
                .evaluator
                .equal_values(&view, &want_view)
                .map_err(|_| AnalysisError::Inconsistent("the VIEW of a lifted state"))?
            {
                continue;
            }
            if self.action_atoms(from, &candidate)? == want_atoms {
                return Ok(candidate);
            }
        }
        if from == rep {
            return Ok(after.clone());
        }
        Err(AnalysisError::Inconsistent(
            "a step of the VIEW word has no matching actual step",
        ))
    }

    /// The step of `from = σ_q(r)` matching the representative `rep =
    /// σ_c(r)`'s step to `after = σ_c(t)`: `σ_q(t)`, which must be a
    /// successor of `from` (or `from` itself) with the same action atoms.
    fn shifted_step(
        &mut self,
        shifted: Shifted,
        from: &StateVals,
        rep: &StateVals,
        after: &StateVals,
    ) -> Result<StateVals, AnalysisError> {
        let inconsistent = |_: String| AnalysisError::Inconsistent("a shifted VIEW state");
        let full = |s: &StateVals| -> Result<Vec<dive_value::Value>, AnalysisError> {
            s.iter()
                .cloned()
                .collect::<Option<Vec<_>>>()
                .ok_or(AnalysisError::Inconsistent("a shifted VIEW state"))
        };
        let (from_full, rep_full, after_full) = (full(from)?, full(rep)?, full(after)?);
        let var = shifted.var;
        let (q, from_red) = shift::reduce(self.model, &from_full, var).map_err(inconsistent)?;
        let (c, rep_red) = shift::reduce(self.model, &rep_full, var).map_err(inconsistent)?;
        if from_red != rep_red {
            return Err(AnalysisError::Inconsistent(
                "a lifted state outside its shifted VIEW class",
            ));
        }
        let t = shift::strip(self.model, &after_full, var, &c).map_err(inconsistent)?;
        let want: StateVals = shift::prepend(self.model, &t, var, &q)
            .map_err(inconsistent)?
            .into_iter()
            .map(Some)
            .collect();
        let want_atoms = self.action_atoms(rep, after)?;
        if self.candidates(from)?.contains(&want) && self.action_atoms(from, &want)? == want_atoms {
            return Ok(want);
        }
        Err(AnalysisError::Inconsistent(
            "a step of the shifted VIEW word has no matching actual step",
        ))
    }

    fn view(&self, state: &StateVals) -> Result<dive_value::Value, AnalysisError> {
        let view = self
            .model
            .view
            .as_ref()
            .ok_or(AnalysisError::Inconsistent("VIEW word without a VIEW"))?;
        self.model
            .evaluator
            .eval_scoped(&view.pred.scope, view.pred.expr, &St::state(state.clone()))
            .map_err(|_| AnalysisError::Inconsistent("the VIEW of a lifted state"))
    }

    /// Every action atom of the violated property on the step `before` to `after`.
    fn action_atoms(
        &mut self,
        before: &StateVals,
        after: &StateVals,
    ) -> Result<Vec<bool>, AnalysisError> {
        let st = St::action(before.clone(), after.clone());
        let mut truth = Vec::new();
        for (p, prepared) in self.model.property_claims().iter().zip(self.plans) {
            if p.name != self.target {
                continue;
            }
            let plan = &prepared.plan;
            let mut context = StateContext {
                property: &p.name,
                errors: self.errors,
                control: self.control,
                attribution: true,
                position: None,
            };
            for (a, pred) in plan.atoms.iter().enumerate() {
                if pred.kind == AtomKind::Action {
                    truth.push(atom(self.model, plan, a, &st, &mut context)?);
                }
            }
        }
        Ok(truth)
    }

    /// `from`'s successors in the model, in generation order, then the
    /// stutter.
    fn candidates(&self, from: &StateVals) -> Result<Vec<StateVals>, AnalysisError> {
        let model = self.model;
        let ev = &model.evaluator;
        let holds = |pred: &dive_model::Pred, st: &St| {
            ev.eval_scoped(&pred.scope, pred.expr, st)
                .map(|v| matches!(v, dive_value::Value::Bool(true)))
        };
        let mut out: Vec<StateVals> = Vec::new();
        let mut failed = false;
        let outcome = ev.successors(&model.actions, from, &mut |s| {
            let state: StateVals = s.state.into();
            if state.iter().any(Option::is_none) {
                return Flow::Continue;
            }
            let here = St::state(state.clone());
            let step = St::action(from.clone(), state.clone());
            let mut keep = true;
            for c in &model.constraints {
                match holds(&c.pred, &here) {
                    Ok(true) => {}
                    Ok(false) => keep = false,
                    Err(_) => failed = true,
                }
            }
            for c in &model.action_constraints {
                match holds(&c.pred, &step) {
                    Ok(true) => {}
                    Ok(false) => keep = false,
                    Err(_) => failed = true,
                }
            }
            if failed {
                return Flow::Stop;
            }
            if keep && !out.contains(&state) {
                out.push(state);
            }
            Flow::Continue
        });
        if failed || outcome.is_err() {
            return Err(AnalysisError::Inconsistent(
                "the successors of a lifted VIEW state cannot be generated",
            ));
        }
        if !out.contains(from) {
            out.push(from.clone());
        }
        Ok(out)
    }
}
