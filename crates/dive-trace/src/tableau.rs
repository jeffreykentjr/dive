//! TLC's tableau check of the successors of an expanded state, for a model
//! whose only temporal property is `<>Q`, with `Q` a closed state predicate,
//! and which has no fairness.
//!
//! TLC negates the property to `[]~Q`. Its tableau has one node, whose only
//! state predicate is `~Q`. A state has the node when it is initial, or a
//! successor of a state with the node, and `~Q` holds on it. When TLC expands
//! a state with the node, it generates every successor first (checking
//! invariants and implied actions on each), then evaluates `~Q` on every
//! successor (`LiveCheck.addNextState`, `TableauLiveChecker.addNextState`).
//! An evaluation error there is the error TLC reports, with the behavior up to
//! the expanded state.
//!
//! [`eventually_state_predicate`] recognizes exactly that shape; any other
//! model keeps its named refusal. The validator replays the claim on a fresh
//! private runtime: `~Q` holds on every state of the word, so the last state
//! has the node; `Next` generates the successors of every state without an
//! error; no successor of an earlier state makes `Q` fail; and on the last
//! state's successors, `Q` evaluates or raises exactly the claimed error, on at
//! least one of them. TLC visits the successors in hash order, so any other
//! error there is refused rather than ordered.

use dive_eval::{ErrorClass, EvalError, HostControl, St};
use dive_ir::{Arg, Effects, Expr, ExprId, Level, OpRef, StdOp};
use dive_model::{Model, Pred};
use dive_value::Value;

use crate::row_demand::FormulaError;

/// The most expression nodes the purity walk visits.
const WALK_LIMIT: usize = 100_000;

/// The state predicate `Q` of the model's only temporal property `<>Q`, when
/// TLC's tableau check of a successor is exactly the evaluation of `~Q` on it:
/// no fairness, `VIEW`, `SYMMETRY`, `CONSTRAINT` or `ACTION_CONSTRAINT`, and
/// `Q` closed, state-level, without `TLCGet`, configured constants or
/// effects. `None` otherwise.
///
/// ```
/// use std::sync::Arc;
/// let src = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
///            Next == x' = x\nLive == <>(x = 1)\nSpec == Init /\\ [][Next]_x\n====\n";
/// let analysis = dive_sema::analyze_source("M.tla", src, &Default::default());
/// let ir = Arc::new(dive_ir::lower(&analysis)?);
/// let cfg = dive_config::parse("SPECIFICATION Spec\nPROPERTY Live\n").into_config().unwrap();
/// let model = dive_model::bind(ir, &cfg, &dive_model::BindOptions::tlc())?;
/// assert!(dive_trace::tableau::eventually_state_predicate(&model).is_some());
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[must_use]
pub fn eventually_state_predicate(model: &Model) -> Option<Pred> {
    if !model.temporals.is_empty()
        || model.view.is_some()
        || model.symmetry.is_some()
        || model.symmetry_reduction.is_some()
        || !model.constraints.is_empty()
        || !model.action_constraints.is_empty()
        || model.has_runtime_names()
        || model.property_claims().len() != 1
    {
        return None;
    }
    let [property] = model.implied_temporals.as_slice() else {
        return None;
    };
    let ev = &model.evaluator;
    let mut pred = property.pred.clone();
    for _ in 0..64 {
        if pred.scope.has_substitutions() {
            return None;
        }
        match model.ir.expr(pred.expr) {
            Expr::Def(def) => {
                let target = ev.redirected(*def);
                let definition = model.ir.def(target);
                if ev.is_recursive(target)
                    || definition.std.is_some()
                    || ev.is_value_override(target)
                {
                    return None;
                }
                let scope = ev.scope_enter(&pred.scope, target).ok()?;
                pred = Pred::new(definition.body, scope);
            }
            Expr::Label { body, .. } | Expr::Selected(body) => {
                pred = Pred::new(*body, pred.scope.clone());
            }
            Expr::Eventually(q) => {
                let q = Pred::new(*q, pred.scope.clone());
                let node = model.ir.node(q.expr);
                return (node.level <= Level::State
                    && !node.effects.intersects(
                        Effects::IMPURE
                            | Effects::LIVE_TLCGET
                            | Effects::OPEN
                            | Effects::USES_ENABLED
                            | Effects::TEMPORAL,
                    )
                    && pure(model, q.expr, true))
                .then_some(q);
            }
            _ => return None,
        }
    }
    None
}

/// Whether the expression reaches no `TLCGet`, operator parameter, instance
/// substitution or unbound name. A `strict` walk also excludes configured
/// constants.
fn pure(model: &Model, root: ExprId, strict: bool) -> bool {
    let ev = &model.evaluator;
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![root];
    let follow = |def: dive_ir::DefId, pending: &mut Vec<ExprId>| {
        let target = ev.redirected(def);
        let definition = model.ir.def(target);
        if ev.is_value_override(target) {
            return false;
        }
        if let Some(op) = definition.std {
            !matches!(op, StdOp::TlcTLCGet | StdOp::TlcExtTLCGetOrDefault)
        } else {
            pending.push(definition.body);
            true
        }
    };
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        if seen.len() > WALK_LIMIT {
            return false;
        }
        let expr = model.ir.expr(id);
        let admitted = match expr {
            Expr::Apply { callee, args } => {
                args.iter().all(|arg| matches!(arg, Arg::Expr { .. }))
                    && match callee {
                        OpRef::Def(def) => follow(*def, &mut pending),
                        OpRef::Std(op) => {
                            !matches!(op, StdOp::TlcTLCGet | StdOp::TlcExtTLCGetOrDefault)
                        }
                        OpRef::Builtin(_) => true,
                        _ => false,
                    }
            }
            Expr::Def(def) => follow(*def, &mut pending),
            Expr::Let { defs, .. } => defs.iter().all(|def| follow(*def, &mut pending)),
            Expr::Const(_) => !strict,
            Expr::SubstRef { .. } | Expr::Unbound(_) | Expr::Unevaluable(_) => false,
            _ => true,
        };
        if !admitted {
            return false;
        }
        expr.for_each_child(|child| pending.push(child));
    }
    true
}

fn refused(why: impl Into<String>) -> FormulaError {
    FormulaError::Reference(format!("tableau successor endpoint: {}", why.into()))
}

/// A TLC error is the claim's business; anything else stops the replay.
fn tlc_error(error: EvalError) -> Result<EvalError, FormulaError> {
    match error.class() {
        ErrorClass::Eval => Ok(error),
        ErrorClass::Unsupported => Err(refused(error.to_string())),
        _ => Err(FormulaError::Evaluation(error)),
    }
}

/// The validator's reconstruction of the tableau check.
pub(crate) struct Program {
    q: Pred,
}

/// An invalid claim: the state (numbered from 0) and why.
pub(crate) type Refutation = (usize, String);

impl Program {
    /// Reconstructs `Q` before any expression is evaluated.
    pub(crate) fn prepare(model: &Model) -> Result<Self, FormulaError> {
        let q = eventually_state_predicate(model)
            .ok_or_else(|| refused("the model is not a single `<>Q` property without fairness"))?;
        if model.next.is_none() || model.actions.is_empty() {
            return Err(refused("no next-state actions"));
        }
        for action in &model.actions {
            if model
                .ir
                .node(action.expr())
                .effects
                .intersects(Effects::IMPURE | Effects::LIVE_TLCGET)
                || action.scope().has_substitutions()
                || model.evaluator.action_shares_side_effects(action)
                || !pure(model, action.expr(), false)
            {
                return Err(refused("Next reads TLCGet, draws, or has effects"));
            }
        }
        Ok(Self { q })
    }

    /// The value of `Q` on `state`; the inner error is a TLC error.
    fn holds(
        &self,
        model: &Model,
        state: &crate::State,
    ) -> Result<Result<bool, EvalError>, FormulaError> {
        match model.eval(&self.q, &St::state(state.clone())) {
            Ok(Value::Bool(b)) => Ok(Ok(b)),
            Ok(_) => Err(refused("the property's state predicate is not a Boolean")),
            Err(error) => tlc_error(error).map(Err),
        }
    }

    /// Replays the claim that TLC's tableau check of a successor of the last
    /// of `states` raises `ec` at `endpoint`. `level` sets `TLCGet("level")`.
    #[allow(
        clippy::too_many_lines,
        reason = "one ordered replay of TLC's expansions of the word"
    )]
    pub(crate) fn replay(
        &self,
        model: &Model,
        states: &[crate::State],
        ec: &str,
        endpoint: &crate::TableauSuccessorEndpoint,
        level: &dyn Fn(usize),
        control: Option<&dyn HostControl>,
    ) -> Result<Result<(), Refutation>, FormulaError> {
        let poll = || {
            control.map_or(Ok(()), |control| {
                control
                    .check()
                    .map_err(|error| FormulaError::Evaluation(EvalError::interrupted(error)))
            })
        };
        let Some(last) = states.len().checked_sub(1) else {
            return Ok(Err((0, "the word has no state".into())));
        };
        // `~Q` on every state of the word: each has the tableau node.
        for (k, state) in states.iter().enumerate() {
            poll()?;
            level(k + 1);
            match self.holds(model, state)? {
                Ok(false) => {}
                Ok(true) => {
                    return Err(refused(format!(
                        "the property's predicate holds on state {}, so the word does not show that the last state has a tableau node",
                        k + 1
                    )));
                }
                Err(_) => {
                    return Err(refused(format!(
                        "the property's predicate fails on state {}",
                        k + 1
                    )));
                }
            }
        }
        let mut hits = 0_usize;
        let mut successors = 0_usize;
        for (k, state) in states.iter().enumerate() {
            let mut generated = Vec::new();
            let mut incomplete = false;
            let mut ordinal = 0_u64;
            for action in &model.actions {
                poll()?;
                level(k + 1);
                let mut sink = |candidate: &dive_eval::next::Successor<'_>| {
                    if candidate.complete() {
                        generated.push(candidate.state.iter().cloned().collect::<crate::State>());
                        dive_eval::next::Flow::Continue
                    } else {
                        incomplete = true;
                        dive_eval::next::Flow::Stop
                    }
                };
                match model
                    .evaluator
                    .next_states(action, state, ordinal, &mut sink)
                {
                    Ok(outcome) => ordinal = ordinal.saturating_add(outcome.emitted),
                    Err(failure) => {
                        let _tlc = tlc_error(failure.error)?;
                        return Ok(Err((
                            k,
                            "Next fails on this state, before TLC checks the tableau of its successors"
                                .into(),
                        )));
                    }
                }
                if incomplete {
                    return Err(refused("an incomplete successor"));
                }
            }
            for successor in &generated {
                poll()?;
                if k == last {
                    level(k + 2);
                    for invariant in &model.invariants {
                        if !matches!(
                            model.eval(&invariant.pred, &St::state(successor.clone())),
                            Ok(Value::Bool(true))
                        ) {
                            return Err(refused(format!(
                                "invariant {} does not hold on a successor of the last state",
                                invariant.name
                            )));
                        }
                    }
                    level(k + 1);
                    let step = St::action(state.clone(), successor.clone());
                    for property in &model.implied_actions {
                        if !matches!(model.eval(&property.pred, &step), Ok(Value::Bool(true))) {
                            return Err(refused(format!(
                                "action property {} does not hold on a step from the last state",
                                property.name
                            )));
                        }
                    }
                }
                level(k + 2);
                match self.holds(model, successor)? {
                    Ok(_) => {}
                    Err(_) if k < last => {
                        return Ok(Err((
                            k,
                            "TLC's tableau check of a successor of this state fails first".into(),
                        )));
                    }
                    Err(error) => {
                        if !error.is_eval_exception()
                            || error.ec().name() != ec
                            || !endpoint.matches_error(model, &error)
                        {
                            return Err(refused(
                                "a successor of the last state raises a different error; TLC's successor order decides which it reports",
                            ));
                        }
                        hits += 1;
                    }
                }
            }
            if k == last {
                successors = generated.len();
            }
        }
        if successors == 0 {
            return Ok(Err((last, "the last state has no successor".into())));
        }
        if hits == 0 {
            return Ok(Err((
                last,
                "no successor of the last state raises the claimed tableau error".into(),
            )));
        }
        Ok(Ok(()))
    }
}
