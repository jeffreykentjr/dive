//! Totality of a temporal formula's state-level parts on one state.

use std::sync::Arc;

use dive_eval::{ConstBinding, ErrorClass, EvalError, SlotView};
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
                || !matches!(
                    state_parts(self, &pred.scope, pred.expr, state, true, 64)?,
                    Part::Total
                )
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
                || !matches!(
                    state_parts(self, &pred.scope, pred.expr, state, false, 64)?,
                    Part::Total
                )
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

/// A temporal property's state-level part that raised an evaluation error on
/// an initial state (#1716).
#[derive(Debug)]
pub struct InitialTemporalError {
    /// The initial state.
    pub state: Arc<[Option<Value>]>,
    /// The error.
    pub error: EvalError,
    /// Initial states generated.
    pub generated: u64,
    /// Distinct initial states.
    pub distinct: u64,
}

/// TLC's first event on the initial states under temporal properties.
#[derive(Debug)]
#[non_exhaustive]
pub enum InitialTemporalOrder {
    /// Every state-level part of the temporal properties evaluates on the
    /// initial states TLC queues: the check's own verdict stands.
    Clear,
    /// A part raised an evaluation error and no invariant or implied initial
    /// predicate fails on an initial state: TLC reports the error.
    Error(InitialTemporalError),
    /// A part raised an evaluation error on an initial state at or before one
    /// where an invariant or implied initial predicate fails. TLC prints the
    /// violation's trace and then reports the error.
    BehindViolation,
    /// The walk does not follow the initial predicate or a property, an
    /// invariant or constraint does not evaluate, a part is not a Boolean, or
    /// Init has more than [`INITIAL_STATE_LIMIT`] states.
    Unknown,
}

impl Model {
    /// TLC's first event on the initial states under this model's temporal
    /// properties.
    ///
    /// TLC first enumerates Init in order, checking the invariants and
    /// implied initial predicates on each new state and stopping at the first
    /// that fails. Then, on each queued state in order, it evaluates the
    /// state-level parts of the temporal properties, as
    /// [`Self::temporal_state_parts_total`] walks them. An evaluation error in
    /// a part is reported (`GENERAL`, exit 255) ahead of the violation, any
    /// deadlock and any later state. An error in Init itself comes first.
    ///
    /// A tableau node's predicates are evaluated in turn until one is false,
    /// so only the `S` of a property `<>S`, alone on its node, is certain to
    /// be reached. An error found only in a part of another shape is not
    /// reported. `poll` runs once per state and may interrupt.
    ///
    /// # Errors
    /// As [`Self::temporal_state_parts_total`], or `poll`'s error.
    pub fn first_initial_temporal_error(
        &self,
        poll: &mut dyn FnMut() -> Result<(), EvalError>,
    ) -> Result<InitialTemporalOrder, EvalError> {
        if self.temporals.is_empty() && self.implied_temporals.is_empty() {
            return Ok(InitialTemporalOrder::Clear);
        }
        if !init_is_walked(self) {
            return Ok(InitialTemporalOrder::Unknown);
        }
        for property in self.temporals.iter().chain(&self.implied_temporals) {
            let pred = &property.pred;
            if pred.scope.has_substitutions()
                || self.evaluator.scope_has_effects(&pred.scope)
                || !startup_admits(self, &pred.scope, pred.expr, 64)?
            {
                return Ok(InitialTemporalOrder::Unknown);
            }
        }
        let phase = match init_phase(self, poll)? {
            Ok(phase) => phase,
            Err(order) => return Ok(order),
        };
        let InitialQueue {
            queued,
            violation,
            generated,
            distinct,
        } = phase;
        // TLC's tableau phase over the queued states. A tableau node's state
        // predicates are evaluated in turn until one is false, so an error in
        // a part of another shape is certain only if TLC reaches it. Either
        // way an error ends the run with the same class and counts.
        for state in queued {
            poll()?;
            for property in self.temporals.iter().chain(&self.implied_temporals) {
                let pred = &property.pred;
                let part = match eventually_state(self, pred.expr, 64) {
                    Some(body) => state_parts(self, &pred.scope, body, &state, false, 64)?,
                    None => match state_parts(self, &pred.scope, pred.expr, &state, true, 64)? {
                        // TLC may not reach it; a certain error must follow.
                        Part::Error(_) => continue,
                        other => other,
                    },
                };
                match part {
                    Part::Total => {}
                    Part::Error(_) if violation.is_some() => {
                        return Ok(InitialTemporalOrder::BehindViolation);
                    }
                    Part::Error(error) => {
                        return Ok(InitialTemporalOrder::Error(InitialTemporalError {
                            state,
                            error,
                            generated: u64::try_from(generated).unwrap_or(u64::MAX),
                            distinct: u64::try_from(distinct).unwrap_or(u64::MAX),
                        }));
                    }
                    Part::NotBoolean | Part::Unknown => {
                        return Ok(InitialTemporalOrder::Unknown);
                    }
                }
            }
        }
        Ok(InitialTemporalOrder::Clear)
    }

    /// The initial states TLC queues before it evaluates a temporal
    /// property's state predicates on any of them, in its order: Init's
    /// states inside the constraints up to and including the first, inside
    /// them or not, that violates an invariant or implied initial predicate.
    ///
    /// `None` when Init has effects or fails, a constraint or invariant does
    /// not evaluate to a Boolean, or Init has more than
    /// [`INITIAL_STATE_LIMIT`] states. `None` also when a state violates an
    /// invariant and Init reads names (strings, model values, record fields):
    /// the names' order decides which states come before the violation, and
    /// TLC's is not known (D-010). `poll` runs once per state and may
    /// interrupt.
    ///
    /// # Errors
    /// An interruption, or `poll`'s error.
    pub fn initial_queue(
        &self,
        poll: &mut dyn FnMut() -> Result<(), EvalError>,
    ) -> Result<Option<InitialQueue>, EvalError> {
        if !init_is_walked(self) {
            return Ok(None);
        }
        let queue = init_phase(self, poll)?.ok();
        Ok(queue.filter(|queue| queue.violation.is_none() || !init_reads_names(self)))
    }

    /// What the state-level parts of the temporal properties do on `state`,
    /// one of the initial states a check has already enumerated. A check
    /// tests each initial state with this first and walks Init again
    /// ([`Self::first_initial_temporal_error`]) only when exactly one `S` of a
    /// property `<>S` errs on exactly one of them.
    ///
    /// # Errors
    /// As [`Self::temporal_state_parts_total`].
    pub fn initial_temporal_parts(
        &self,
        state: &Arc<[Option<Value>]>,
    ) -> Result<InitialParts, EvalError> {
        let mut parts = InitialParts::default();
        for property in self.temporals.iter().chain(&self.implied_temporals) {
            let pred = &property.pred;
            if pred.scope.has_substitutions() || self.evaluator.scope_has_effects(&pred.scope) {
                parts.unclassified = true;
                continue;
            }
            if let Some(body) = eventually_state(self, pred.expr, 64) {
                match state_parts(self, &pred.scope, body, state, false, 64)? {
                    Part::Total => {}
                    Part::Error(_) => parts.eventually_errors += 1,
                    Part::NotBoolean => parts.eventually_not_boolean = true,
                    Part::Unknown => parts.unclassified = true,
                }
                continue;
            }
            match state_parts(self, &pred.scope, pred.expr, state, true, 64)? {
                Part::Total => {}
                Part::Error(_) => parts.other_failure = true,
                // A subscript is not a Boolean, and TLC evaluates it after Next.
                Part::NotBoolean | Part::Unknown => parts.unclassified = true,
            }
        }
        Ok(parts)
    }
}

/// What the state-level parts of the temporal properties do on one initial
/// state ([`Model::initial_temporal_parts`]).
#[derive(Debug, Default)]
#[non_exhaustive]
pub struct InitialParts {
    /// Properties `<>S` whose `S` raises an evaluation error.
    pub eventually_errors: usize,
    /// An `S` of a property `<>S` is not a Boolean (TLC's 2102).
    pub eventually_not_boolean: bool,
    /// A part of another shape raises an evaluation error.
    pub other_failure: bool,
    /// A property whose shape, substitutions or effects the walk does not
    /// follow.
    pub unclassified: bool,
}

/// What TLC's enumeration of Init leaves ([`Model::initial_queue`]).
#[derive(Debug)]
pub struct InitialQueue {
    /// The queued initial states in order.
    pub queued: Vec<Arc<[Option<Value>]>>,
    /// What ended the enumeration before Init was exhausted.
    pub violation: Option<InitialViolation>,
    /// Initial states generated.
    pub generated: usize,
    /// Distinct initial states.
    pub distinct: usize,
}

/// The initial state, queued or not, at which TLC's enumeration of Init ends
/// because it violates an invariant or implied initial predicate.
#[derive(Clone, Debug)]
pub struct InitialViolation {
    /// The state.
    pub state: Arc<[Option<Value>]>,
    /// The name of the first predicate it violates.
    pub name: String,
    /// Whether that predicate is an invariant.
    pub invariant: bool,
    /// Which of the predicates of its kind that share the name it is
    /// ([`crate::occurrence`]).
    pub occurrence: Option<usize>,
}

/// Whether Init can be enumerated again here: it has no effects and no
/// substituted scope.
fn init_is_walked(model: &Model) -> bool {
    model.init_actions.iter().all(|action| {
        !(model
            .ir
            .node(action.expr())
            .effects
            .intersects(dive_ir::Effects::IMPURE)
            || model.evaluator.action_shares_side_effects(action)
            || action.scope().has_substitutions())
    })
}

/// Whether the initial predicates may read a name: a string, a model value or
/// a record field. An operator outside the arithmetic, set and sequence
/// modules, an instance substitution and a constant that is not a number, a
/// Boolean or an interval count as names.
fn init_reads_names(model: &Model) -> bool {
    use dive_ir::{Expr, OpRef};

    let plain = |value: &Value| match value {
        Value::Bool(_) | Value::Int(_) | Value::BigInt(_) => true,
        Value::Set(set) => set.as_interval().is_some(),
        _ => false,
    };
    let mut seen = std::collections::BTreeSet::new();
    // The scope is that of the predicate itself, and not of a definition.
    let mut pending: Vec<_> = model
        .init
        .iter()
        .map(|init| (init.pred.expr, Some(init.pred.scope.clone())))
        .collect();
    while let Some((id, scope)) = pending.pop() {
        let expr = model.ir.expr(id);
        let mut definitions = Vec::new();
        let mut constants = Vec::new();
        match expr {
            Expr::Str(_)
            | Expr::Record(_)
            | Expr::RecordSet(_)
            | Expr::Subst { .. }
            | Expr::SubstRef { .. } => return true,
            Expr::Def(definition) => definitions.push(*definition),
            Expr::Let { defs, .. } => definitions.extend(defs.iter().copied()),
            Expr::Const(constant) => constants.push(*constant),
            Expr::Local(local) => {
                if let Some(scope) = &scope {
                    match model.evaluator.scope_slot(scope, *local) {
                        SlotView::Unset => {}
                        SlotView::Value(value) if plain(&value) => {}
                        SlotView::Lazy(argument, scope) => pending.push((argument, Some(scope))),
                        _ => return true,
                    }
                }
            }
            _ => {}
        }
        for operator in expr.op_refs() {
            match operator {
                OpRef::Def(definition) => definitions.push(*definition),
                OpRef::Const(constant) => constants.push(*constant),
                OpRef::Std(op) if !counts(*op) => return true,
                OpRef::Subst(_) => return true,
                _ => {}
            }
        }
        for constant in constants {
            match model.evaluator.constant_binding(constant) {
                Some(ConstBinding::Value(value)) if plain(&value) => {}
                Some(ConstBinding::Def(definition)) => definitions.push(definition),
                _ => return true,
            }
        }
        for definition in definitions {
            let definition = model.evaluator.redirected(definition);
            if !seen.insert(definition) {
                continue;
            }
            if let Some(value) = model.evaluator.value_override(definition) {
                if !plain(&value) {
                    return true;
                }
                continue;
            }
            match model.ir.def(definition).std {
                Some(op) if !counts(op) => return true,
                Some(_) => {}
                None => pending.push((model.ir.def(definition).body, None)),
            }
        }
        pending.extend(
            expr.children()
                .into_iter()
                .map(|child| (child, scope.clone())),
        );
    }
    false
}

/// Whether `op` makes no name of its own.
fn counts(op: dive_ir::StdOp) -> bool {
    matches!(
        op.module(),
        "Naturals" | "Integers" | "Sequences" | "FiniteSets"
    )
}

/// TLC's Init phase ([`Model::first_initial_temporal_error`]), or the answer
/// when the walk stops there: `Clear` when Init itself fails (the check
/// reports that), `Unknown` for a state the walk does not follow.
fn init_phase(
    model: &Model,
    poll: &mut dyn FnMut() -> Result<(), EvalError>,
) -> Result<Result<InitialQueue, InitialTemporalOrder>, EvalError> {
    use dive_eval::next::Flow;
    #[allow(
        clippy::mutable_key_type,
        reason = "a value's interior mutability is its caches, which never change its equality or hash"
    )]
    let mut seen = std::collections::HashSet::new();
    let mut queued: Vec<Arc<[Option<Value>]>> = Vec::new();
    let mut violation = None;
    let mut generated = 0_usize;
    let mut unknown = false;
    let mut failure = None;
    // `None`: a state this walk does not follow.
    let mut visit = |state: Arc<[Option<Value>]>| -> Result<Option<Flow>, EvalError> {
        poll()?;
        if !seen.insert(state.clone()) {
            return Ok(Some(Flow::Continue));
        }
        let st = dive_eval::St::state(state.clone());
        let mut kept = true;
        for constraint in &model.constraints {
            let pred = &constraint.pred;
            match evaluated(model.evaluator.eval_scoped(&pred.scope, pred.expr, &st))? {
                Some(Value::Bool(true)) => {}
                // TLC checks the state's invariants and does not queue it.
                Some(Value::Bool(false)) => {
                    kept = false;
                    break;
                }
                _ => return Ok(None),
            }
        }
        if kept {
            queued.push(state.clone());
        }
        let invariants = model.invariants.iter().enumerate();
        let implied = model.implied_inits.iter().enumerate();
        for (invariant, (index, named)) in invariants
            .map(|named| (true, named))
            .chain(implied.map(|named| (false, named)))
        {
            let pred = &named.pred;
            match evaluated(model.evaluator.eval_scoped(&pred.scope, pred.expr, &st))? {
                Some(Value::Bool(true)) => {}
                Some(Value::Bool(false)) => {
                    violation = Some(violated(model, state, invariant, index));
                    return Ok(Some(Flow::Stop));
                }
                _ => return Ok(None),
            }
        }
        Ok(Some(Flow::Continue))
    };
    let outcome = model
        .evaluator
        .init_states(&model.init_actions, &mut |candidate| {
            generated += 1;
            if generated > INITIAL_STATE_LIMIT || !candidate.complete() {
                unknown = true;
                return Flow::Stop;
            }
            match visit(candidate.state.into()) {
                Ok(Some(flow)) => flow,
                Ok(None) => {
                    unknown = true;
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
        Ok(_) => {}
        Err(failure)
            if matches!(
                failure.error.class(),
                ErrorClass::Eval | ErrorClass::Unsupported
            ) =>
        {
            return Ok(Err(InitialTemporalOrder::Clear));
        }
        Err(failure) => return Err(failure.error),
    }
    if unknown {
        return Ok(Err(InitialTemporalOrder::Unknown));
    }
    Ok(Ok(InitialQueue {
        distinct: queued.len(),
        queued,
        violation,
        generated,
    }))
}

/// The violation by `state` of invariant `index`, or of that implied initial
/// predicate.
fn violated(
    model: &Model,
    state: Arc<[Option<Value>]>,
    invariant: bool,
    index: usize,
) -> InitialViolation {
    let checks = if invariant {
        &model.invariants
    } else {
        &model.implied_inits
    };
    let names = checks.iter().map(|named| named.name.as_str());
    InitialViolation {
        state,
        name: checks[index].name.clone(),
        invariant,
        occurrence: crate::occurrence(names, index),
    }
}

/// The most initial states
/// [`Model::first_initial_next_error_precedes_temporal_errors`] and
/// [`Model::first_initial_temporal_error`] enumerate.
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

/// The state predicate `S` of a property `<>S`, through definitions without
/// arguments. TLC's tableau for its negation `[]~S` has one node, whose only
/// state predicate is `~S`, so TLC evaluates `S` on every initial state it
/// queues.
fn eventually_state(
    model: &Model,
    expression: dive_ir::ExprId,
    fuel: u32,
) -> Option<dive_ir::ExprId> {
    let fuel = fuel.checked_sub(1)?;
    let expr = model.ir.expr(expression);
    match expr {
        dive_ir::Expr::Def(definition)
        | dive_ir::Expr::Apply {
            callee: dive_ir::OpRef::Def(definition),
            ..
        } => eventually_state(model, plain_body(model, *definition, expr)?, fuel),
        dive_ir::Expr::Eventually(body)
            if model.ir.node(*body).level == dive_ir::Level::State
                && !may_reach_enabled(model, *body, &mut 4096) =>
        {
            Some(*body)
        }
        _ => None,
    }
}

/// Whether `expression` may evaluate `ENABLED`, whose errors TLC's tableau
/// reports by a path not measured here. `true` once `budget` nodes are seen.
fn may_reach_enabled(model: &Model, expression: dive_ir::ExprId, budget: &mut u32) -> bool {
    let Some(left) = budget.checked_sub(1) else {
        return true;
    };
    *budget = left;
    let expr = model.ir.expr(expression);
    if matches!(expr, dive_ir::Expr::Enabled(_)) {
        return true;
    }
    if let dive_ir::Expr::Def(definition)
    | dive_ir::Expr::Apply {
        callee: dive_ir::OpRef::Def(definition),
        ..
    } = expr
        && may_reach_enabled(model, model.ir.def(*definition).body, budget)
    {
        return true;
    }
    expr.children()
        .into_iter()
        .any(|child| may_reach_enabled(model, child, budget))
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
/// An unrecognized temporal shape is not total, and under `--compat=tlc`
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
fn state_parts(
    model: &Model,
    scope: &dive_eval::Scope,
    expression: dive_ir::ExprId,
    state: &Arc<[Option<Value>]>,
    outer: bool,
    fuel: u32,
) -> Result<Part, EvalError> {
    let Some(fuel) = fuel.checked_sub(1) else {
        return Ok(Part::Unknown);
    };
    let node = model.ir.node(expression);
    match node.level {
        dive_ir::Level::Constant | dive_ir::Level::State => {
            let st = dive_eval::St::state(state.clone());
            return match model.evaluator.eval_scoped(scope, expression, &st) {
                Ok(Value::Bool(_)) => Ok(Part::Total),
                Ok(_) => Ok(Part::NotBoolean),
                // A temporal formula met as a predicate: a shape the walk
                // does not follow, not an error TLC raises.
                Err(error) if error.ec() == dive_eval::Ec::FormulaInPredicate => Ok(Part::Unknown),
                Err(error) if error.class() == ErrorClass::Eval => Ok(Part::Error(error)),
                Err(error) if error.class() == ErrorClass::Unsupported => Ok(Part::Unknown),
                Err(error) => Err(error),
            };
        }
        // TLC rejects such an action at startup (2214); the default profile
        // checks it with its TLA+ meaning, after Next (D-048).
        dive_ir::Level::Action => {
            return Ok(if model.evaluator.options().is_tlc() {
                Part::Unknown
            } else {
                Part::Total
            });
        }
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
        return Ok(Part::Total);
    }
    if outer && fairness(model, expression, fuel) {
        return Ok(Part::Total);
    }
    if outer
        && let dive_ir::Expr::Always(inner) = expr
        && (matches!(
            model.ir.expr(*inner),
            dive_ir::Expr::Always(_) | dive_ir::Expr::Wf { .. }
        ) || weak_fairness_definition(model, *inner))
    {
        return state_parts(model, scope, *inner, state, outer, fuel);
    }
    if let dive_ir::Expr::LeadsTo(from, to) = expr
        && constant_leads_to_holds(model, scope, *from, *to, outer)?
    {
        return Ok(Part::Total);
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
        _ => return Ok(Part::Unknown),
    };
    if let Some(definition) = definition {
        let Some(body) = plain_body(model, definition, expr) else {
            return Ok(Part::Unknown);
        };
        return state_parts(model, scope, body, state, outer, fuel);
    }
    for child in expr.children() {
        match state_parts(model, scope, child, state, outer, fuel)? {
            Part::Total => {}
            other => return Ok(other),
        }
    }
    Ok(Part::Total)
}

/// What [`state_parts`] found on one state.
enum Part {
    /// Every state-level part evaluated to a Boolean.
    Total,
    /// The first part it reached raised this evaluation error.
    Error(EvalError),
    /// The first part it reached evaluated to a value that is not a Boolean.
    NotBoolean,
    /// A shape, substitution or limit the walk does not follow.
    Unknown,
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
