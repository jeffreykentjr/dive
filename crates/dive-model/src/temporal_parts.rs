//! Totality of a temporal formula's state-level parts on one state.

use std::sync::Arc;

use dive_eval::{ErrorClass, EvalError};
use dive_value::Value;

use crate::Model;

impl Model {
    /// Whether every state-level part of every temporal property evaluates on
    /// `state`.
    ///
    /// TLC evaluates the state predicates of a property's tableau on a state
    /// before it evaluates Next there, so an error in one of them is reported
    /// ahead of a Next error on the same state. `false` means that order is
    /// not excluded: a part failed, or the formula has a shape, substitution
    /// or effect this walk does not follow.
    ///
    /// # Errors
    /// An evaluation failure other than an ordinary or unsupported evaluation
    /// error, such as an interruption.
    pub fn temporal_state_parts_total(
        &self,
        state: &Arc<[Option<Value>]>,
    ) -> Result<bool, EvalError> {
        for property in self.temporals.iter().chain(&self.implied_temporals) {
            let pred = &property.pred;
            if pred.scope.has_substitutions()
                || self.evaluator.scope_has_effects(&pred.scope)
                || !state_parts_total(self, &pred.scope, pred.expr, state, true, 64)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether every state-level part of every temporal formula, fairness
    /// included, evaluates to a Boolean on `state`, with no part TLC evaluates
    /// later skipped.
    ///
    /// [`Self::temporal_state_parts_total`] skips the parts TLC evaluates on a
    /// state only after its own Next; on an earlier state TLC evaluates them
    /// too. Under `--compat=tlc` an action-level part is never proved.
    ///
    /// # Errors
    /// As [`Self::temporal_state_parts_total`].
    pub fn temporal_parts_total_everywhere(
        &self,
        state: &Arc<[Option<Value>]>,
    ) -> Result<bool, EvalError> {
        for property in self.temporals.iter().chain(&self.implied_temporals) {
            let pred = &property.pred;
            if pred.scope.has_substitutions()
                || self.evaluator.scope_has_effects(&pred.scope)
                || !state_parts_total(self, &pred.scope, pred.expr, state, false, 64)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a Next error on the initial state `reported` is what TLC
    /// reports under this model's temporal properties.
    ///
    /// TLC evaluates the tableau's state predicates on all initial states
    /// before it evaluates Next on any of them, and it finishes each earlier
    /// initial state, temporal checks on its row included, before it reaches a
    /// later one. So `reported` must be the first initial state the
    /// constraints admit, in the order Init enumerates them, and
    /// [`Self::temporal_state_parts_total`] must hold on every admitted
    /// initial state. The properties must also have no shape TLC rejects
    /// before it computes a state.
    ///
    /// The initial predicate is enumerated again here, so `false` is also the
    /// answer when it has effects, leaves a variable unassigned, fails, or
    /// yields more than [`INITIAL_STATE_LIMIT`] states. `poll` runs once per
    /// state and may interrupt.
    ///
    /// # Errors
    /// As [`Self::temporal_state_parts_total`], or `poll`'s error.
    pub fn first_initial_next_error_precedes_temporal_errors(
        &self,
        reported: &Arc<[Option<Value>]>,
        poll: &mut dyn FnMut() -> Result<(), EvalError>,
    ) -> Result<bool, EvalError> {
        use dive_eval::next::Flow;
        for action in &self.init_actions {
            if self
                .ir
                .node(action.expr())
                .effects
                .intersects(dive_ir::Effects::IMPURE)
                || self.evaluator.action_shares_side_effects(action)
                || action.scope().has_substitutions()
            {
                return Ok(false);
            }
        }
        for property in self.temporals.iter().chain(&self.implied_temporals) {
            let pred = &property.pred;
            if !startup_admits(self, &pred.scope, pred.expr, 64)? {
                return Ok(false);
            }
        }
        let mut total = true;
        let mut admitted = 0_usize;
        let mut generated = 0_usize;
        let mut failure = None;
        let mut visit = |state: &Arc<[Option<Value>]>| -> Result<bool, EvalError> {
            poll()?;
            let st = dive_eval::St::state(state.clone());
            for constraint in &self.constraints {
                let pred = &constraint.pred;
                match evaluated(self.evaluator.eval_scoped(&pred.scope, pred.expr, &st))? {
                    Some(Value::Bool(true)) => {}
                    // TLC neither queues nor checks a state outside the model.
                    Some(Value::Bool(false)) => return Ok(true),
                    _ => return Ok(false),
                }
            }
            admitted += 1;
            if admitted == 1 && state != reported {
                return Ok(false);
            }
            self.temporal_state_parts_total(state)
        };
        let outcome = self
            .evaluator
            .init_states(&self.init_actions, &mut |candidate| {
                generated += 1;
                if generated > INITIAL_STATE_LIMIT || !candidate.complete() {
                    total = false;
                    return Flow::Stop;
                }
                match visit(&candidate.state.into()) {
                    Ok(true) => Flow::Continue,
                    Ok(false) => {
                        total = false;
                        Flow::Stop
                    }
                    Err(error) => {
                        failure = Some(error);
                        Flow::Stop
                    }
                }
            });
        if let Some(error) = failure {
            return Err(error);
        }
        match outcome {
            Ok(_) => Ok(total && admitted > 0),
            Err(failure)
                if matches!(
                    failure.error.class(),
                    ErrorClass::Eval | ErrorClass::Unsupported
                ) =>
            {
                Ok(false)
            }
            Err(failure) => Err(failure.error),
        }
    }
}

/// The most initial states
/// [`Model::first_initial_next_error_precedes_temporal_errors`] enumerates.
pub const INITIAL_STATE_LIMIT: usize = 65_536;

/// An evaluation result with ordinary evaluation failures as `None`.
fn evaluated(result: Result<Value, EvalError>) -> Result<Option<Value>, EvalError> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if matches!(error.class(), ErrorClass::Eval | ErrorClass::Unsupported) => {
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

/// Whether `expression` has none of the shapes TLC rejects while it builds
/// the liveness checker, before any state exists: a constant-level operand of
/// a temporal operator or Boolean connective that fails or is not a Boolean,
/// and, under `--compat=tlc`, `<=>` between temporal formulas (the default
/// profile checks it with its TLA+ meaning, D-048). Fairness is not entered.
/// This is not the whole of TLC's start-up check.
fn startup_admits(
    model: &Model,
    scope: &dive_eval::Scope,
    expression: dive_ir::ExprId,
    fuel: u32,
) -> Result<bool, EvalError> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Ok(false);
    };
    if model.ir.node(expression).level == dive_ir::Level::Constant {
        let constant = model
            .evaluator
            .eval_scoped(scope, expression, &dive_eval::St::constant());
        return Ok(matches!(evaluated(constant)?, Some(Value::Bool(_))));
    }
    let expr = model.ir.expr(expression);
    let children: Vec<dive_ir::ExprId> = match expr {
        dive_ir::Expr::Def(definition)
        | dive_ir::Expr::Apply {
            callee: dive_ir::OpRef::Def(definition),
            ..
        } => {
            let Some(body) = plain_body(model, *definition, expr) else {
                // An operator with arguments is a state predicate to TLC.
                return Ok(true);
            };
            vec![body]
        }
        dive_ir::Expr::Equiv(left, right) => {
            if model.evaluator.options().is_tlc()
                && [left, right]
                    .iter()
                    .any(|side| model.ir.node(**side).level == dive_ir::Level::Temporal)
            {
                return Ok(false);
            }
            vec![*left, *right]
        }
        dive_ir::Expr::If { cond, then, other } => vec![*cond, *then, *other],
        dive_ir::Expr::Junction { .. }
        | dive_ir::Expr::Not(_)
        | dive_ir::Expr::Implies(..)
        | dive_ir::Expr::Always(_)
        | dive_ir::Expr::Eventually(_)
        | dive_ir::Expr::LeadsTo(..) => expr.children(),
        _ => return Ok(true),
    };
    for child in children {
        if !startup_admits(model, scope, child, fuel)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The body of a definition referenced without arguments, unless it is
/// redirected, overridden, recursive or a standard operator.
fn plain_body(
    model: &Model,
    definition: dive_ir::DefId,
    reference: &dive_ir::Expr,
) -> Option<dive_ir::ExprId> {
    if let dive_ir::Expr::Apply { args, .. } = reference
        && !args.is_empty()
    {
        return None;
    }
    if model.evaluator.redirected(definition) != definition
        || model.evaluator.is_value_override(definition)
    {
        return None;
    }
    let definition = model.ir.def(definition);
    (definition.params.is_empty() && !definition.recursive && definition.std.is_none())
        .then_some(definition.body)
}

/// Whether every state-level part of the temporal formula `expression`
/// evaluates to a Boolean on `state`; TLC stops on any other value too.
/// An unrecognised temporal shape is not total, and under `--compat=tlc`
/// neither is an action outside the forms below: TLC rejects it.
///
/// `outer` holds while only definitions and Boolean connectives enclose
/// `expression`. There TLC splits `[]<>p` and `<>[]p` with a non-temporal `p`
/// off the tableau and evaluates `p` only when it checks a component, after
/// Next, so such a `p`, state predicate or action, is skipped as well. The
/// same holds for `WF` and `SF`, subscript included, alone or under a
/// quantifier bounded by constant sets. `[][]F` is `[]F` and `[]WF_v(A)` is
/// `WF_v(A)`; TLC rejects `[]` of `SF` or of a quantifier at startup. `F ~> G`
/// with a constant `F` is `TRUE` to TLC when `F` is `FALSE`, and `[]<>G` when
/// it is `TRUE`.
fn state_parts_total(
    model: &Model,
    scope: &dive_eval::Scope,
    expression: dive_ir::ExprId,
    state: &Arc<[Option<Value>]>,
    outer: bool,
    fuel: u32,
) -> Result<bool, EvalError> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Ok(false);
    };
    let node = model.ir.node(expression);
    match node.level {
        dive_ir::Level::Constant | dive_ir::Level::State => {
            let st = dive_eval::St::state(state.clone());
            return match model.evaluator.eval_scoped(scope, expression, &st) {
                Ok(Value::Bool(_)) => Ok(true),
                Ok(_) => Ok(false),
                Err(error)
                    if matches!(error.class(), ErrorClass::Eval | ErrorClass::Unsupported) =>
                {
                    Ok(false)
                }
                Err(error) => Err(error),
            };
        }
        // TLC rejects such an action at startup (2214); the default profile
        // checks it with its TLA+ meaning, after Next (D-048).
        dive_ir::Level::Action => return Ok(!model.evaluator.options().is_tlc()),
        dive_ir::Level::Temporal => {}
    }
    let expr = model.ir.expr(expression);
    if outer
        && let dive_ir::Expr::Always(inner) | dive_ir::Expr::Eventually(inner) = expr
        && let (dive_ir::Expr::Always(_), dive_ir::Expr::Eventually(body))
        | (dive_ir::Expr::Eventually(_), dive_ir::Expr::Always(body)) =
            (expr, model.ir.expr(*inner))
        && model.ir.node(*body).level != dive_ir::Level::Temporal
    {
        return Ok(true);
    }
    if outer && fairness(model, expression, fuel) {
        return Ok(true);
    }
    if outer
        && let dive_ir::Expr::Always(inner) = expr
        && (matches!(
            model.ir.expr(*inner),
            dive_ir::Expr::Always(_) | dive_ir::Expr::Wf { .. }
        ) || weak_fairness_definition(model, *inner))
    {
        return state_parts_total(model, scope, *inner, state, outer, fuel);
    }
    if let dive_ir::Expr::LeadsTo(from, to) = expr
        && constant_leads_to_holds(model, scope, *from, *to, outer)?
    {
        return Ok(true);
    }
    let outer = outer
        && !matches!(
            expr,
            dive_ir::Expr::Always(_)
                | dive_ir::Expr::Eventually(_)
                | dive_ir::Expr::LeadsTo(..)
                | dive_ir::Expr::Wf { .. }
                | dive_ir::Expr::Sf { .. }
        );
    let definition = match expr {
        dive_ir::Expr::Def(definition) => Some(*definition),
        dive_ir::Expr::Apply {
            callee: dive_ir::OpRef::Def(definition),
            args,
        } if args.is_empty() => Some(*definition),
        dive_ir::Expr::Junction { .. }
        | dive_ir::Expr::Not(_)
        | dive_ir::Expr::Implies(..)
        | dive_ir::Expr::Equiv(..)
        | dive_ir::Expr::Always(_)
        | dive_ir::Expr::Eventually(_)
        | dive_ir::Expr::LeadsTo(..)
        | dive_ir::Expr::Wf { .. }
        | dive_ir::Expr::Sf { .. } => None,
        _ => return Ok(false),
    };
    if let Some(definition) = definition {
        let Some(body) = plain_body(model, definition, expr) else {
            return Ok(false);
        };
        return state_parts_total(model, scope, body, state, outer, fuel);
    }
    for child in expr.children() {
        if !state_parts_total(model, scope, child, state, outer, fuel)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `expression` names a definition, without arguments, whose body is
/// a `WF`.
fn weak_fairness_definition(model: &Model, expression: dive_ir::ExprId) -> bool {
    let expr = model.ir.expr(expression);
    let (dive_ir::Expr::Def(definition)
    | dive_ir::Expr::Apply {
        callee: dive_ir::OpRef::Def(definition),
        ..
    }) = expr
    else {
        return false;
    };
    plain_body(model, *definition, expr)
        .is_some_and(|body| matches!(model.ir.expr(body), dive_ir::Expr::Wf { .. }))
}

/// Whether `from ~> to` with a constant `from` needs no evaluation before
/// Next: `FALSE ~> to` is `TRUE` to TLC, and `TRUE ~> p` with a non-temporal
/// `p` is `[]<>p`, split off the tableau like it where `outer` holds.
fn constant_leads_to_holds(
    model: &Model,
    scope: &dive_eval::Scope,
    from: dive_ir::ExprId,
    to: dive_ir::ExprId,
    outer: bool,
) -> Result<bool, EvalError> {
    if model.ir.node(from).level != dive_ir::Level::Constant {
        return Ok(false);
    }
    let from = model
        .evaluator
        .eval_scoped(scope, from, &dive_eval::St::constant());
    Ok(match evaluated(from)? {
        Some(Value::Bool(false)) => true,
        Some(Value::Bool(true)) => {
            outer
                && matches!(
                    model.ir.node(to).level,
                    dive_ir::Level::Constant | dive_ir::Level::State
                )
        }
        _ => false,
    })
}

/// `WF`/`SF`, or one under quantifiers whose bounds are constant sets,
/// directly or through a definition.
fn fairness(model: &Model, expression: dive_ir::ExprId, fuel: u32) -> bool {
    let Some(fuel) = fuel.checked_sub(1) else {
        return false;
    };
    match model.ir.expr(expression) {
        dive_ir::Expr::Wf { .. } | dive_ir::Expr::Sf { .. } => true,
        dive_ir::Expr::Quant {
            kind: dive_ir::QuantKind::Forall | dive_ir::QuantKind::Exists,
            bounds,
            body,
        } => {
            bounds.iter().all(|bound| {
                bound
                    .domain
                    .is_some_and(|domain| model.ir.node(domain).level == dive_ir::Level::Constant)
            }) && fairness(model, *body, fuel)
        }
        dive_ir::Expr::Def(definition)
        | dive_ir::Expr::Apply {
            callee: dive_ir::OpRef::Def(definition),
            ..
        } => {
            if model.evaluator.redirected(*definition) != *definition
                || model.evaluator.is_value_override(*definition)
            {
                return false;
            }
            let definition = model.ir.def(*definition);
            !definition.recursive
                && definition.std.is_none()
                && fairness(model, definition.body, fuel)
        }
        _ => false,
    }
}
