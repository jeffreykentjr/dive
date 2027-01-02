//! Direct temporal semantics on an ultimately periodic word.
//!
//! This module has no tableau, graph search, or successor enumerator. Each
//! subformula yields a truth value at every position of the given word.

use std::cell::RefCell;
use std::collections::HashMap;

use dive_eval::{ConstBinding, Scope, SlotView, St, SubstitutedCall, takes_values};
use dive_ir::{
    Arg, ConstId, DefId, DefScope, Effects, Expr, ExprId, JunctionKind, Level, OpRef, QuantKind,
    StdOp,
};
use dive_model::{Model, Pred};
use dive_value::Value;

use crate::State;
use crate::enabled::{EnabledError, enabled_value};

mod membership;
mod prefix;
pub mod shift;
mod truth;
pub(crate) use prefix::demands;
pub use prefix::{PartValues, TemporalRole, refutes_prefix, refutes_prefix_despite_errors};
use truth::Truth;

/// Why temporal evaluation cannot establish a truth value.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum TemporalError {
    /// A typed cooperative interruption, never a temporal truth value/refusal.
    Interrupted(dive_eval::EvalError),
    /// The word or a predicate is malformed.
    Invalid(String),
    /// A named feature cannot be decided independently yet.
    Unsupported(String),
    /// A bug the evaluator reports in itself, never a truth value/refusal.
    Fault(String),
}

impl std::fmt::Display for TemporalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invalid(s) => write!(f, "invalid temporal word: {s}"),
            Self::Unsupported(s) => write!(f, "unsupported temporal validation: {s}"),
            Self::Fault(s) => write!(f, "temporal validation failed: {s}"),
            Self::Interrupted(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for TemporalError {}

impl From<dive_eval::EvalError> for TemporalError {
    fn from(error: dive_eval::EvalError) -> Self {
        Self::evaluation(error, "")
    }
}

impl TemporalError {
    /// The validator's own data is inconsistent: a bug, never a feature it
    /// does not decide.
    fn bug(what: &str) -> Self {
        dive_eval::EvalError::bug(what).into()
    }

    pub(crate) fn evaluation(error: dive_eval::EvalError, context: &str) -> Self {
        match error.class() {
            dive_eval::ErrorClass::Interrupted => Self::Interrupted(error),
            dive_eval::ErrorClass::Bug => Self::Fault(format!("{context}{error}")),
            _ => Self::Unsupported(format!("{context}{error}")),
        }
    }
}

/// Evaluates `formula` at every position of an ultimately periodic word.
/// The last position is followed by `back_to`; setting it to the last
/// position describes infinite stuttering. This evaluates the formula only:
/// callers must separately check initial states, transitions and constraints.
///
/// ```
/// use std::sync::Arc;
/// use dive_trace::temporal::evaluate_lasso;
/// use dive_model::Pred;
/// use dive_value::Value;
/// let src = "---- MODULE M ----\nVARIABLE x\nInit == x = TRUE\n\
///            Next == x' = ~x\nP == []<>x\n====\n";
/// let analysis = dive_sema::analyze_source("M.tla", src, &Default::default());
/// let ir = Arc::new(dive_ir::lower(&analysis)?);
/// let cfg = dive_config::parse("INIT Init\nNEXT Next\n").into_config().unwrap();
/// let model = dive_model::bind(ir, &cfg, &dive_model::BindOptions::tlc())?;
/// let p = model.ir.root_def("P").unwrap();
/// let pred = Pred::new(model.ir.def(p).body, model.evaluator.scope(p).expect("valid scope"));
/// let states = vec![Arc::from([Some(Value::Bool(true))]),
///                   Arc::from([Some(Value::Bool(false))])];
/// assert_eq!(evaluate_lasso(&model, &pred, &states, 0)?, vec![true, true]);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// # Errors
/// Invalid words or nonboolean atoms; side effects, unbounded/dynamic
/// temporal quantification, opaque scoped atoms, checker introspection,
/// resource bounds, or an `ENABLED` the dive-eval evaluator cannot decide. A
/// string or model value created after binding under encounter order
/// refuses ([`crate::RUNTIME_NAMES_UNSUPPORTED`]), whatever the truth.
pub fn evaluate_lasso(
    model: &Model,
    formula: &Pred,
    states: &[State],
    back_to: usize,
) -> Result<Vec<bool>, TemporalError> {
    evaluate_lasso_closing(model, formula, states, back_to, None)
}

/// [`evaluate_lasso`] for a loop that closes on a `VIEW`: the last state's
/// step goes to `closing`, which stands for `states[back_to]` from then on.
/// Steps are evaluated on the actual states; `closing` is `None` for a loop
/// that closes on `states[back_to]` itself.
///
/// # Errors
/// As [`evaluate_lasso`].
pub fn evaluate_lasso_closing(
    model: &Model,
    formula: &Pred,
    states: &[State],
    back_to: usize,
    closing: Option<&State>,
) -> Result<Vec<bool>, TemporalError> {
    evaluate_lasso_in(model, formula, states, back_to, closing, None)
}

/// [`evaluate_lasso_closing`], checking every atom read on the loop against
/// the loop's proof that it repeats from its `VIEW` closing successor.
pub(crate) fn evaluate_lasso_in(
    model: &Model,
    formula: &Pred,
    states: &[State],
    back_to: usize,
    closing: Option<&State>,
    cycle: Option<LoopProof<'_>>,
) -> Result<Vec<bool>, TemporalError> {
    let missing = Missing::default();
    lasso(
        model,
        formula,
        (states, back_to),
        (closing, cycle),
        &missing,
    )
}

/// The truth of a formula at the start of a word, and the error of a part of it
/// that the truth does not depend on.
pub(crate) type Decided = (bool, Option<dive_eval::EvalError>);

/// [`evaluate_lasso_in`] at the first position. Where a part of the formula
/// raises an error of the specification, the answer is the value that the
/// formula has whatever that part is: `~([]<>(x = 0) \/ []<>(1 \div x = 0))` is
/// false on a word with `x = 0` forever. Each part without a value counts as
/// true and then as false wherever it is met, negated where the formula negates
/// it, which bounds the truth of the whole from above and from below.
///
/// # Errors
/// As [`evaluate_lasso`], also when the formula depends on a part without a
/// value.
pub(crate) fn decide_lasso(
    model: &Model,
    formula: &Pred,
    (states, back_to): (&[State], usize),
    (closing, cycle): (Option<&State>, Option<LoopProof<'_>>),
) -> Result<Decided, TemporalError> {
    let first = |missing: &Missing| {
        lasso(model, formula, (states, back_to), (closing, cycle), missing)?
            .first()
            .copied()
            .ok_or_else(|| TemporalError::bug("an empty temporal truth vector"))
    };
    let strict = Missing::default();
    let refusal = match first(&strict) {
        Ok(truth) => return Ok((truth, None)),
        Err(error @ TemporalError::Unsupported(_)) => error,
        Err(error) => return Err(error),
    };
    let Some(error) = strict.error.into_inner() else {
        return Err(refusal);
    };
    for bound in [true, false] {
        let missing = Missing {
            value: Some(bound),
            ..Missing::default()
        };
        match first(&missing) {
            Ok(truth) if truth != bound => return Ok((truth, Some(error))),
            Ok(_) | Err(TemporalError::Unsupported(_)) => {}
            Err(error) => return Err(error),
        }
    }
    Err(refusal)
}

/// What a part of a formula is where the specification gives it no value.
#[derive(Default)]
struct Missing {
    /// The value of such a part, where the formula does not negate it. `None`
    /// makes it an error.
    value: Option<bool>,
    /// The first error of such a part.
    error: RefCell<Option<dive_eval::EvalError>>,
}

fn lasso(
    model: &Model,
    formula: &Pred,
    (states, back_to): (&[State], usize),
    (closing, cycle): (Option<&State>, Option<LoopProof<'_>>),
    missing: &Missing,
) -> Result<Vec<bool>, TemporalError> {
    model
        .evaluator
        .validate_model_context(&model.ir, &model.names)
        .map_err(|error| TemporalError::Unsupported(error.to_string()))?;
    model
        .evaluator
        .validate_predicate(&formula.scope, formula.expr)
        .map_err(TemporalError::from)?;
    if model.has_runtime_names() {
        return Err(TemporalError::Unsupported(
            crate::RUNTIME_NAMES_UNSUPPORTED.to_owned(),
        ));
    }
    if states.is_empty() || back_to >= states.len() {
        return Err(TemporalError::Invalid("invalid lasso back edge".into()));
    }
    if states
        .iter()
        .any(|s| s.len() != model.ir.vars().len() || s.iter().any(Option::is_none))
    {
        return Err(TemporalError::Invalid(
            "a lasso state does not assign every variable".into(),
        ));
    }
    if states.len() > Word::LIMIT {
        return Err(TemporalError::Unsupported(format!(
            "temporal validation word length {} exceeds {}",
            states.len(),
            Word::LIMIT
        )));
    }
    for (i, state) in states.iter().enumerate() {
        if i % 256 == 0 {
            model.evaluator.poll_host_control()?;
        }
        crate::trace::validate_state_names(model, state).map_err(TemporalError::Unsupported)?;
    }
    let guard = crate::enabled::ComposeGuard::install(model);
    let mut cx = Word {
        model,
        states,
        back_to,
        closing,
        cycle,
        cells: 0,
        stutters: None,
        argument: false,
        membership: membership::Membership::default(),
        levels: WalkMemo::default(),
        contexts: WalkMemo::default(),
        fault: None,
        missing: Some(missing),
        negated: false,
    };
    let truth = cx
        .eval(formula.expr, &formula.scope, 0)
        .map(|t| t.unpack(states.len()));
    if matches!(truth, Err(TemporalError::Interrupted(_))) {
        return truth;
    }
    if guard.composed() {
        return Err(TemporalError::Unsupported(
            crate::COMPOSITION_UNSUPPORTED.to_owned(),
        ));
    }
    if model.has_runtime_names() {
        return Err(TemporalError::Unsupported(
            crate::RUNTIME_NAMES_UNSUPPORTED.to_owned(),
        ));
    }
    truth
}

/// Preflight for finite predicates used to certify a periodic behavior.
/// Refuse search-dependent or opaque reads before evaluating anything.
pub(crate) fn check_periodic_context(model: &Model, pred: &Pred) -> Result<(), TemporalError> {
    model
        .evaluator
        .validate_model_context(&model.ir, &model.names)
        .map_err(|error| TemporalError::Unsupported(error.to_string()))?;
    model
        .evaluator
        .validate_predicate(&pred.scope, pred.expr)
        .map_err(TemporalError::from)?;
    if model.ir.nodes().get(pred.expr.index()).is_none() {
        return Err(TemporalError::bug("missing periodic predicate expression"));
    }
    if model.evaluator.source_may_have_effects(pred.expr)
        || model.evaluator.scope_shares_side_effects(&pred.scope)
    {
        return Err(TemporalError::Unsupported(
            "side effects, dynamic bindings or ENABLED in periodic behavior validation".into(),
        ));
    }
    Word {
        model,
        states: &[],
        back_to: 0,
        closing: None,
        cycle: None,
        cells: 0,
        stutters: None,
        argument: false,
        membership: membership::Membership::default(),
        levels: WalkMemo::default(),
        contexts: WalkMemo::default(),
        fault: None,
        missing: None,
        negated: false,
    }
    .check_atom_context(pred.expr, &pred.scope)
}

/// The expression actuals of a call.
fn actuals(args: &[Arg]) -> impl Iterator<Item = ExprId> + '_ {
    args.iter().filter_map(|arg| match arg {
        Arg::Expr { expr, .. } => Some(*expr),
        Arg::Op { .. } => None,
    })
}

/// An `ENABLED` refusal as a temporal refusal. Action composition keeps its
/// feature name, so `ENABLED A` and `[][A]_x` refuse the same composition
/// alike ([`crate::COMPOSITION_UNSUPPORTED`]).
fn enabled_refusal(e: &EnabledError, context: &str) -> TemporalError {
    match e {
        EnabledError::Interrupted(error) => TemporalError::Interrupted(error.clone()),
        EnabledError::Unsupported(feature) if feature == crate::COMPOSITION_UNSUPPORTED => {
            TemporalError::Unsupported(feature.clone())
        }
        EnabledError::Fault(_) => TemporalError::Fault(format!("{context}{e}")),
        _ => TemporalError::Unsupported(format!("{context}{e}")),
    }
}

/// Whether an application of `op` reads TLC's action composition setting. It
/// is fixed for a run, unlike what else `TLCGet` returns.
fn reads_composition(ir: &dive_ir::Ir, op: Option<StdOp>, args: &[Arg]) -> bool {
    op == Some(StdOp::TlcTLCGet)
        && matches!(args, [Arg::Expr { expr, .. }]
            if matches!(ir.expr(*expr), Expr::Str(key)
                if key.as_ref() == "-Dtlc2.tool.impl.Tool.cdot"))
}

/// Entering `INSTANCE ... WITH` evaluates its strict bindings eagerly:
/// refuse a binding from another model's context or with side effects
/// before entering. Names it creates are refused after evaluation
/// ([`crate::RUNTIME_NAMES_UNSUPPORTED`]).
fn substitution_is_pure(
    model: &Model,
    scope: &Scope,
    bindings: &[dive_ir::SubstBinding],
) -> Result<(), TemporalError> {
    let ev = &model.evaluator;
    let pure = ev.validate_scope(scope).is_ok()
        && bindings.iter().all(|binding| {
            model.ir.decls().get(binding.decl.index()).is_some()
                && match binding.value {
                    Arg::Expr { expr, .. } => {
                        ev.validate_predicate(scope, expr).is_ok()
                            && !ev.source_may_have_effects(expr)
                    }
                    Arg::Op { .. } => true,
                }
        });
    if pure {
        Ok(())
    } else {
        Err(TemporalError::Unsupported(
            "INSTANCE substitution with side effects or a foreign context".into(),
        ))
    }
}

// One bounded table per kind of source walk, discarded with this word or preflight.
// Slot collisions replace an entry. Every hit also checks the full expression,
// analysis mode and the frozen evaluator's retained pure bindings.
struct WalkMemo<T>(RefCell<HashMap<usize, (ExprId, bool, Scope, T)>>);

impl<T> Default for WalkMemo<T> {
    fn default() -> Self {
        Self(RefCell::default())
    }
}

impl<T: Copy> WalkMemo<T> {
    const SLOTS: usize = 4096;

    fn get(&self, model: &Model, expr: ExprId, mode: bool, scope: &Scope) -> Option<T> {
        let entries = self.0.borrow();
        let (stored, old_mode, old_scope, result) = entries.get(&(expr.index() % Self::SLOTS))?;
        (*stored == expr
            && *old_mode == mode
            && scope.shares_pure_source_walk(old_scope, &model.evaluator, expr))
        .then_some(*result)
    }

    fn remember(&self, expr: ExprId, mode: bool, scope: Scope, result: T) {
        self.0
            .borrow_mut()
            .insert(expr.index() % Self::SLOTS, (expr, mode, scope, result));
    }
}

/// The proof that a loop closing on a state other than its target repeats
/// forever: every atom read on the loop is checked against it.
#[derive(Clone, Copy)]
pub(crate) enum LoopProof<'a> {
    /// The loop closes on the `VIEW` ([`crate::view_cycle`]).
    View(&'a crate::view_cycle::Cycle),
    /// The loop closes on a shifted state ([`shift`]).
    Shift(&'a shift::ShiftWord),
}

impl LoopProof<'_> {
    fn step(
        self,
        model: &Model,
        i: usize,
        scope: &Scope,
        expr: ExprId,
        truth: bool,
    ) -> Result<(), TemporalError> {
        match self {
            Self::View(cycle) => cycle.step(model, i, scope, expr, truth),
            Self::Shift(shift) => shift.action(i, scope, expr, truth),
        }
    }

    fn enabled(
        self,
        model: &Model,
        i: usize,
        scope: &Scope,
        action: ExprId,
        sub: Option<ExprId>,
        truth: bool,
    ) -> Result<(), TemporalError> {
        match self {
            Self::View(cycle) => cycle.enabled(model, i, scope, action, sub, truth),
            Self::Shift(shift) => shift.enabled(i, &Pred::new(action, scope.clone()), sub, truth),
        }
    }

    /// Whether `action` is known to be `value` on the step from position
    /// `i` under the proof.
    fn decides(self, i: usize, scope: &Scope, action: ExprId, value: bool) -> bool {
        match self {
            Self::View(cycle) => cycle.decides(i, scope, action, value),
            Self::Shift(shift) => shift.decides(i, scope, action, value),
        }
    }

    fn stutters(
        self,
        model: &Model,
        i: usize,
        scope: &Scope,
        sub: ExprId,
        same: bool,
    ) -> Result<(), TemporalError> {
        match self {
            Self::View(cycle) => cycle.stutters(model, i, scope, sub, same),
            Self::Shift(shift) => shift.unchanged(i, scope, sub, same),
        }
    }
}

struct Word<'a> {
    model: &'a Model,
    states: &'a [State],
    back_to: usize,
    /// The successor of the last state when the loop closes on a `VIEW`.
    closing: Option<&'a State>,
    /// The proof that a `VIEW`-closed loop repeats; every atom read on the
    /// loop is checked against it.
    cycle: Option<LoopProof<'a>>,
    cells: usize,
    stutters: Option<(ExprId, Truth)>,
    /// Whether the formula is reached through an operator's argument, with no
    /// temporal operator in between. TLC keeps a `<<A>>_v` there whole and
    /// reads `A` first; a written one reads `v` first.
    argument: bool,
    membership: membership::Membership,
    levels: WalkMemo<Level>,
    contexts: WalkMemo<()>,
    /// The error a claim places in the last position, for [`demands`].
    fault: Option<prefix::Fault<'a>>,
    /// What a part without a value is on a lasso.
    missing: Option<&'a Missing>,
    /// Whether the formula negates the part under evaluation.
    negated: bool,
}

impl Word<'_> {
    const LIMIT: usize = 1_000_000;

    /// The state the step from position `i` goes to: the next position, or
    /// from the last one the loop target or its `VIEW` closing successor.
    fn successor(&self, i: usize) -> &State {
        if i + 1 < self.states.len() {
            &self.states[i + 1]
        } else {
            self.closing.unwrap_or(&self.states[self.back_to])
        }
    }

    /// Keeps an error of a part of the formula for the claim, if any.
    fn note(&self, error: &dive_eval::EvalError) {
        if let Some(fault) = &self.fault {
            fault.note(error);
        }
    }

    /// The value to take for a part that raises `error`, if any.
    fn missing(&self, error: &dive_eval::EvalError) -> Option<bool> {
        let missing = self.missing.filter(|_| error.is_of_specification())?;
        missing
            .error
            .borrow_mut()
            .get_or_insert_with(|| error.clone());
        missing.value.map(|value| value != self.negated)
    }

    /// The value of a part at a place where the formula negates it.
    fn negation_of(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<Truth, TemporalError> {
        self.negated = !self.negated;
        let truth = self.eval(expr, scope, depth);
        self.negated = !self.negated;
        truth
    }

    fn charge(&mut self, units: usize) -> Result<(), TemporalError> {
        self.cells = self.cells.saturating_add(units);
        if self.cells > Self::LIMIT {
            return Err(TemporalError::Unsupported(format!(
                "temporal validation resource bound: {} work units exceed {} on {} positions",
                self.cells,
                Self::LIMIT,
                self.states.len()
            )));
        }
        self.model.evaluator.poll_host_control()?;
        Ok(())
    }

    /// Runs `walk` with [`Self::argument`] set to `argument`.
    fn under<T>(&mut self, argument: bool, walk: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.argument, argument);
        let result = walk(self);
        self.argument = outer;
        result
    }

    fn leaf(&mut self, expr: ExprId, scope: &Scope) -> Result<Truth, TemporalError> {
        if let Some((var, key)) = self.first_membership(expr, scope, false)
            && let Some(positions) = self.members(var, &key)
        {
            self.check_atom_context(expr, scope)?;
            self.charge(self.states.len().div_ceil(64) + positions.len())?;
            let mut values = Truth::constant(self.states.len(), false);
            for (j, &i) in positions.iter().enumerate() {
                if j % 256 == 0 {
                    self.model.evaluator.poll_host_control()?;
                }
                values.set(i);
            }
            return Ok(values);
        }
        self.charge(self.states.len())?;
        Ok(Truth::pack(&self.atom(expr, scope)?))
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one explicit arm per supported temporal constructor"
    )]
    fn eval(&mut self, expr: ExprId, scope: &Scope, depth: usize) -> Result<Truth, TemporalError> {
        if depth > 256 {
            return Err(TemporalError::Unsupported(
                "temporal validation depth exceeds 256".into(),
            ));
        }
        self.charge(1)?;
        let ev = &self.model.evaluator;
        let node = self
            .model
            .ir
            .nodes()
            .get(expr.index())
            .ok_or_else(|| TemporalError::bug("missing temporal expression"))?;
        if ev.source_may_have_effects(expr) || ev.scope_shares_side_effects(scope) {
            return Err(TemporalError::Unsupported(
                "side effects or dynamically bound constants in temporal validation".into(),
            ));
        }
        if let Expr::Subst { body, bindings } = &node.expr {
            substitution_is_pure(self.model, scope, bindings)?;
            let sc = ev.scope_subst(scope, expr).map_err(TemporalError::from)?;
            return self.eval(*body, &sc, depth + 1);
        }
        if let Expr::SubstRef {
            decl,
            primed: false,
        } = &node.expr
            && let SlotView::Lazy(body, sc) = ev.scope_subst_slot(scope, *decl)
        {
            return self.under(true, |cx| cx.eval(body, &sc, depth + 1));
        }
        if let Expr::Let { body, .. } = &node.expr {
            let sc = ev.scope_let(scope, expr).map_err(TemporalError::from)?;
            return self.eval(*body, &sc, depth + 1);
        }
        if let Expr::Local(r) = &node.expr
            && let SlotView::Lazy(body, sc) = ev.scope_slot(scope, *r)
        {
            return self.under(true, |cx| cx.eval(body, &sc, depth + 1));
        }
        if let Expr::Apply {
            callee: OpRef::Def(d),
            args,
        } = &node.expr
        {
            let leaf = self.recursive_leaf(scope, *d);
            let d = self.checked_definition(*d)?;
            // A recursive leaf is an atom below, as in TLC.
            if self.model.ir.def(d).std.is_none() && !ev.is_value_override(d) && !leaf {
                let sc = self.scoped_call(scope, d, args, depth + 1, &mut 0)?;
                return self.eval(self.model.ir.def(d).body, &sc, depth + 1);
            }
        }
        if let Expr::Apply {
            callee: OpRef::Param(local),
            args,
        } = &node.expr
        {
            if self
                .native_parameter(scope, *local, args, depth + 1, &mut 0)?
                .is_some()
            {
                return self.leaf(expr, scope);
            }
            let Some((def, called)) =
                self.parameter_call(expr, scope, *local, args, depth + 1, &mut 0)?
            else {
                return self.leaf(expr, scope);
            };
            let body = self.model.ir.def(def).body;
            return self.under(true, |cx| cx.eval(body, &called, depth + 1));
        }
        if let Expr::StepAngle { action, sub } | Expr::StepBox { action, sub } = &node.expr {
            self.charge(self.states.len())?;
            return Ok(Truth::pack(&self.temporal_action(
                *action,
                *sub,
                scope,
                matches!(node.expr, Expr::StepBox { .. }),
                true,
            )?));
        }
        let level = self.scoped_level(expr, scope, depth, &mut 0)?;
        // Keep established state-level temporal lowering (including direct
        // queries through INSTANCE scopes). Only action-level Boolean bodies
        // need one atom to preserve reached nested-query error ordering.
        if level <= Level::Action
            && !node.effects.intersects(Effects::TEMPORAL)
            && (!node.effects.contains(Effects::USES_ENABLED)
                || self.scoped_level_mode(expr, scope, depth, &mut 0, true)? == Level::Action)
        {
            return self.leaf(expr, scope);
        }
        // A value that an `ENABLED` decides is read in its state.
        if level <= Level::Action
            && !node.effects.intersects(Effects::TEMPORAL)
            && takes_values(&node.expr)
            && !self.by_connective(expr, scope, depth)?
        {
            return self.leaf(expr, scope);
        }
        let child = depth + 1;
        let n = self.states.len();
        let words = n.div_ceil(64);
        match &node.expr {
            Expr::Enabled(action) => {
                self.charge(self.states.len())?;
                let pred = Pred::new(*action, scope.clone());
                let values = (0..n)
                    .map(|i| {
                        if i % 256 == 0 {
                            self.model.evaluator.poll_host_control()?;
                        }
                        self.enabled_at(i, &pred, None)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Truth::pack(&values))
            }
            Expr::Always(e) | Expr::Eventually(e) => {
                let values = self.under(false, |cx| cx.eval(*e, scope, child))?;
                self.charge(words)?;
                Ok(values.future(n, self.back_to, matches!(node.expr, Expr::Always(_))))
            }
            Expr::Not(e) => {
                let values = self.negation_of(*e, scope, child)?;
                self.charge(words)?;
                Ok(values.invert())
            }
            Expr::Implies(a, b) | Expr::LeadsTo(a, b) => {
                let a = self.negation_of(*a, scope, child)?;
                let b = self.eval(*b, scope, child)?;
                self.charge(words)?;
                if matches!(node.expr, Expr::Implies(..)) {
                    return Ok(a.combine(&b, |l, r| !l | r));
                }
                self.charge(2 * words)?;
                let eventual = b.future(n, self.back_to, false);
                Ok(a.combine(&eventual, |l, r| !l | r)
                    .future(n, self.back_to, true))
            }
            Expr::Equiv(a, b) => {
                let left = self.eval(*a, scope, child)?;
                let right = self.eval(*b, scope, child)?;
                self.charge(words)?;
                if self.missing.is_none_or(|missing| missing.value.is_none()) {
                    return Ok(left.combine(&right, |l, r| !(l ^ r)));
                }
                let forth = self
                    .negation_of(*a, scope, child)?
                    .combine(&right, |l, r| !l | r);
                let back = self
                    .negation_of(*b, scope, child)?
                    .combine(&left, |l, r| !l | r);
                self.charge(words)?;
                Ok(forth.combine(&back, |l, r| l & r))
            }
            Expr::Junction { kind, items, .. } => {
                let and = *kind == JunctionKind::And;
                self.charge(words)?;
                let mut values = Truth::constant(n, and);
                for item in items {
                    let rhs = self.eval(*item, scope, child)?;
                    self.charge(words)?;
                    values = values.combine(&rhs, |l, r| if and { l & r } else { l | r });
                }
                Ok(values)
            }
            Expr::Quant { kind, body, .. } if *kind != QuantKind::Choose => {
                let scopes = self.finite_scopes(expr, scope, child, &mut 0)?;
                let setup = self.prepare_memberships(*body, &scopes)?;
                let and = *kind == QuantKind::Forall;
                self.charge(words)?;
                let mut values = Truth::constant(n, and);
                for bound in scopes {
                    let rhs = self.eval(*body, &bound, child)?;
                    self.charge(words)?;
                    values = values.combine(&rhs, |l, r| if and { l & r } else { l | r });
                }
                // Only a completed batch earns its setup cost. Charging it
                // before evaluating the bodies can mask a reachable source
                // error in an early binding with a resource refusal.
                if setup != 0 {
                    self.charge(setup)?;
                }
                Ok(values)
            }
            Expr::If { cond, then, other } => {
                if self.scoped_level_mode(*cond, scope, child, &mut 0, true)? == Level::Action {
                    return Err(TemporalError::Unsupported(
                        "TLC liveness rejects action-level conditional guards".into(),
                    ));
                }
                let guards = self.eval(*cond, scope, child)?;
                let yes = self.eval(*then, scope, child)?;
                let no = self.eval(*other, scope, child)?;
                self.charge(words)?;
                if self.missing.is_none_or(|missing| missing.value.is_none()) {
                    return Ok(guards.select(&yes, &no));
                }
                let otherwise = self
                    .negation_of(*cond, scope, child)?
                    .combine(&no, |l, r| !l & r);
                self.charge(words)?;
                Ok(guards
                    .combine(&yes, |l, r| l & r)
                    .combine(&otherwise, |l, r| l | r))
            }
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => {
                let d = self.checked_definition(*d)?;
                let scope = self.scoped_call(scope, d, args, child, &mut 0)?;
                self.eval(self.model.ir.def(d).body, &scope, child)
            }
            Expr::Def(d) => {
                let d = self.checked_definition(*d)?;
                if ev.is_value_override(d) || ev.is_recursive(d) {
                    return Err(TemporalError::Unsupported(
                        "overridden or recursive temporal definition".into(),
                    ));
                }
                let scope = ev.scope_enter(scope, d).map_err(TemporalError::from)?;
                self.eval(self.model.ir.def(d).body, &scope, child)
            }
            Expr::Selected(e) | Expr::Label { body: e, .. } => self.eval(*e, scope, child),
            Expr::Wf { sub, action } | Expr::Sf { sub, action } => {
                self.fairness(*action, *sub, scope, matches!(node.expr, Expr::Sf { .. }))
            }
            other => Err(TemporalError::Unsupported(format!(
                "temporal constructor {}",
                other.tag()
            ))),
        }
    }

    /// Whether a state-level formula that contains `ENABLED` is read by its
    /// connective. Everything else is one value of each state.
    fn by_connective(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<bool, TemporalError> {
        let level = |e: ExprId| self.scoped_level(e, scope, depth + 1, &mut 0);
        Ok(match self.model.ir.expr(expr) {
            Expr::Not(_)
            | Expr::Junction { .. }
            | Expr::Implies(..)
            | Expr::Equiv(..)
            | Expr::Selected(_)
            | Expr::Label { .. } => true,
            // An operator of a standard module has no formula to read.
            Expr::Apply {
                callee: OpRef::Def(def),
                ..
            } => {
                let def = self.checked_definition(*def)?;
                self.model.ir.def(def).std.is_none()
            }
            Expr::If { cond, .. } => level(*cond)? <= Level::State,
            Expr::Quant { kind, bounds, .. } if *kind != QuantKind::Choose => {
                for domain in bounds.iter().filter_map(|bound| bound.domain) {
                    if level(domain)? != Level::Constant {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }

    // GF <<A>>_v implies both WF_v(A) and SF_v(A). This sufficient
    // condition needs no ENABLED search or witness. Checking only the finite
    // prefix would be unsound: the occurrence must be on the repeated cycle.
    fn fairness(
        &mut self,
        action: ExprId,
        sub: ExprId,
        scope: &Scope,
        strong: bool,
    ) -> Result<Truth, TemporalError> {
        if let Some(result) = self.sparse_fairness(action, sub, scope, strong)? {
            return Ok(result);
        }
        self.charge(self.states.len())?;
        let occurrences = self.under(false, |cx| {
            cx.temporal_action(action, sub, scope, false, true)
        })?;
        let recurrent = occurrences[self.back_to..].iter().any(|occurs| *occurs);
        if recurrent {
            Ok(Truth::constant(self.states.len(), true))
        } else {
            self.fair_enabled(action, sub, scope, strong, self.back_to..self.states.len())
        }
    }

    /// Whether `pred` is enabled at position `i`, or with `sub`, whether
    /// `<<pred>>_sub` is, which fairness negates.
    fn enabled_at(
        &self,
        i: usize,
        pred: &Pred,
        sub: Option<ExprId>,
    ) -> Result<bool, TemporalError> {
        let fair = sub.is_some();
        let refused = |e| enabled_refusal(&e, if fair { "fairness " } else { "" });
        let on = match enabled_value(self.model, pred, sub, &self.states[i]).map_err(refused)? {
            Ok(on) => on,
            Err(error) => {
                return self
                    .missing(&error)
                    .map(|value| value != fair)
                    .ok_or_else(|| refused(EnabledError::of_search(error)));
            }
        };
        if let Some(cycle) = self.cycle {
            cycle.enabled(self.model, i, &pred.scope, pred.expr, sub, on)?;
        }
        Ok(on)
    }

    fn fair_enabled(
        &mut self,
        action: ExprId,
        sub: ExprId,
        scope: &Scope,
        strong: bool,
        positions: impl ExactSizeIterator<Item = usize>,
    ) -> Result<Truth, TemporalError> {
        self.charge(positions.len())?;
        // An omitted cycle position is proved disabled. Evaluate every remaining
        // position in source order even after the Boolean answer is known.
        let mut holds = strong || positions.len() < self.states.len() - self.back_to;
        let pred = Pred::new(action, scope.clone());
        for (j, i) in positions.enumerate() {
            if j % 256 == 0 {
                self.model.evaluator.poll_host_control()?;
            }
            let disabled = !self.enabled_at(i, &pred, Some(sub))?;
            holds = if strong {
                holds && disabled
            } else {
                holds || disabled
            };
        }
        Ok(Truth::constant(self.states.len(), holds))
    }

    // Only root variable reads and literal tuples of them are independent of
    // the current quantified frame. Definitions must resolve to this same
    // top-level body in the active CFG. Everything else takes the scoped path.
    fn subscript_key(&self, sub: ExprId, scope: &Scope) -> Option<ExprId> {
        let ir = &self.model.ir;
        let ev = &self.model.evaluator;
        if !scope.shares_pure_source_walk(scope, ev, sub) {
            return None;
        }
        let body = match ir.node(sub).expr {
            Expr::Def(d) => {
                let target = ev.redirected(d);
                let def = ir.def(target);
                if def.scope != DefScope::TopLevel
                    || def.std.is_some()
                    || ev.is_recursive(target)
                    || !def.params.is_empty()
                    || ev.is_value_override(d)
                    || ev.is_value_override(target)
                {
                    return None;
                }
                def.body
            }
            _ => sub,
        };
        let variable = |e| matches!(ir.node(e).expr, Expr::Var { primed: false, .. });
        match &ir.node(body).expr {
            Expr::Tuple(items) if items.iter().copied().all(variable) => Some(body),
            _ if variable(body) => Some(body),
            _ => None,
        }
    }

    // Independent LNAction semantics: a subscript stutter determines the
    // value before the body is evaluated, including the actual closing edge.
    // On a loop closed on the VIEW, an action whose masked value alone
    // decides the result (false under `<<A>>_v`, true under `[A]_v`) is
    // taken before the subscript, which may read data the VIEW drops.
    fn temporal_action(
        &mut self,
        action: ExprId,
        sub: ExprId,
        scope: &Scope,
        boxed: bool,
        retain: bool,
    ) -> Result<Vec<bool>, TemporalError> {
        self.check_atom_context(action, scope)?;
        self.check_scoped_context_mode(sub, scope, 0, &mut 0, false)?;
        if self.scoped_level(sub, scope, 0, &mut 0)? > Level::State {
            return Err(TemporalError::Unsupported(
                "action-level temporal subscript".into(),
            ));
        }
        let ev = &self.model.evaluator;
        let key = retain.then(|| self.subscript_key(sub, scope)).flatten();
        let saved = self.stutters.as_ref().filter(|(id, _)| Some(*id) == key);
        let mut recording = key
            .filter(|_| saved.is_none())
            .map(|_| Truth::constant(self.states.len(), false));
        let mut out = Vec::with_capacity(self.states.len());
        for i in 0..self.states.len() {
            if i % 256 == 0 {
                self.model.evaluator.poll_host_control()?;
            }
            if saved.is_none()
                && let Some(cycle) = self.cycle
                && cycle.decides(i, scope, action, boxed)
            {
                if self.action_at(i, action, scope)? != boxed {
                    return Err(TemporalError::Invalid(format!(
                        "temporal action at position {i} differs between the loop and its VIEW closure"
                    )));
                }
                // A `<<A>>_v` that is written out needs a value of `v` first.
                if !boxed && !self.argument {
                    for at in [&self.states[i], self.successor(i)] {
                        ev.eval_scoped(scope, sub, &St::state(at.clone()))
                            .map_err(|e| {
                                TemporalError::evaluation(
                                    e,
                                    &format!("temporal subscript at position {i}: "),
                                )
                            })?;
                    }
                }
                // The subscript is not checked against the closure here, so
                // this pass's stutters are not reused by later atoms.
                recording = None;
                out.push(boxed);
                continue;
            }
            if self.argument && !boxed && !self.action_at(i, action, scope)? {
                recording = None;
                out.push(false);
                continue;
            }
            let read = |at: &State| ev.eval_scoped(scope, sub, &St::state(at.clone()));
            let same = if let Some((_, column)) = saved {
                column.at(i)
            } else {
                let same = (|| {
                    let before = read(&self.states[i])?;
                    let after = read(self.successor(i))?;
                    ev.same_state_values(&before, &after)
                })()
                // `[A]_v` is TRUE on a step that changes no variable or that
                // `A` allows, also where the subscript has no value. A
                // `<<A>>_v` needs the value.
                .or_else(|error: dive_eval::EvalError| {
                    if boxed
                        && error.class() == dive_eval::ErrorClass::Eval
                        && (self.states[i] == *self.successor(i)
                            || self.action_at(i, action, scope).is_ok_and(|holds| holds))
                    {
                        Ok(true)
                    } else {
                        Err(error)
                    }
                });
                let same = match same {
                    Ok(same) => same,
                    Err(error) => {
                        if let Some(value) = self.missing(&error) {
                            recording = None;
                            out.push(value);
                            continue;
                        }
                        self.note(&error);
                        let place = format!("temporal subscript at position {i}: ");
                        return Err(TemporalError::evaluation(error, &place));
                    }
                };
                if let Some(cycle) = self.cycle {
                    cycle.stutters(self.model, i, scope, sub, same)?;
                }
                if same && let Some(bits) = &mut recording {
                    bits.set(i);
                }
                same
            };
            if same {
                out.push(boxed);
                continue;
            }
            out.push(self.action_at(i, action, scope)?);
        }
        if let Some(pair) = key.zip(recording) {
            self.stutters = Some(pair);
        }
        Ok(out)
    }

    fn action_at(&self, i: usize, action: ExprId, scope: &Scope) -> Result<bool, TemporalError> {
        let st = St::action(self.states[i].clone(), self.successor(i).clone());
        match self.model.evaluator.eval_scoped(scope, action, &st) {
            Ok(Value::Bool(b)) => {
                if let Some(cycle) = self.cycle {
                    cycle.step(self.model, i, scope, action, b)?;
                }
                Ok(b)
            }
            Ok(v) => Err(TemporalError::Unsupported(format!(
                "temporal action at position {i} is {}, not boolean",
                v.kind_name()
            ))),
            Err(e) => {
                if let Some(value) = self.missing(&e) {
                    return Ok(value);
                }
                self.note(&e);
                Err(TemporalError::evaluation(
                    e,
                    &format!("temporal action at position {i}: "),
                ))
            }
        }
    }

    fn atom(&self, expr: ExprId, scope: &Scope) -> Result<Vec<bool>, TemporalError> {
        self.check_atom_context(expr, scope)?;
        let mut out = Vec::with_capacity(self.states.len());
        for (i, state) in self.states.iter().enumerate() {
            if i % 256 == 0 {
                self.model.evaluator.poll_host_control()?;
            }
            let st = St::action(state.clone(), self.successor(i).clone());
            match self.model.evaluator.eval_scoped(scope, expr, &st) {
                Ok(Value::Bool(b)) => {
                    if let Some(cycle) = self.cycle {
                        cycle.step(self.model, i, scope, expr, b)?;
                    }
                    out.push(b);
                }
                Ok(v) => {
                    return Err(TemporalError::Unsupported(format!(
                        "temporal atom at position {i} is {}, not boolean",
                        v.kind_name()
                    )));
                }
                Err(e) => {
                    if let Some(value) = self.missing(&e) {
                        out.push(value);
                        continue;
                    }
                    self.note(&e);
                    return Err(TemporalError::evaluation(
                        e,
                        &format!("temporal atom at position {i}: "),
                    ));
                }
            }
        }
        Ok(out)
    }

    // The original declaration is reachable only when substitution lookup is
    // absent, never for an explicitly unset or opaque binding.
    fn declaration_fallback(
        &self,
        scope: &Scope,
        decl: dive_ir::DeclId,
    ) -> Result<Option<Pred>, TemporalError> {
        let declaration = self.model.ir.decl(decl);
        if declaration.variable {
            return Ok(None);
        }
        let constant = declaration
            .constant
            .ok_or_else(|| TemporalError::bug("missing original substitution declaration"))?;
        self.constant_context(scope, constant)
    }

    fn constant_context(
        &self,
        scope: &Scope,
        constant: ConstId,
    ) -> Result<Option<Pred>, TemporalError> {
        let ev = &self.model.evaluator;
        match ev.constant_binding(constant) {
            Some(ConstBinding::Value(_)) => Ok(None),
            Some(ConstBinding::Def(def)) => {
                let def = self.checked_definition(def)?;
                let target = self.model.ir.def(def);
                if target.level != Level::Constant
                    || ev.is_recursive(def)
                    || !target.params.is_empty()
                {
                    return Err(TemporalError::Unsupported(
                        "nonconstant/recursive/parameterized constant override".into(),
                    ));
                }
                if !ev.is_value_override(def) {
                    Self::check_native(target.std)?;
                }
                let scope = ev.scope_enter(scope, def).map_err(TemporalError::from)?;
                Ok(Some(Pred::new(target.body, scope)))
            }
            None => Err(TemporalError::Unsupported(
                "unbound temporal constant".into(),
            )),
        }
    }

    /// Whether a call of `def` in `scope` is a recursive leaf, on a state or
    /// a step ([`dive_eval::Evaluator::recursive_action_leaf`]), outside any
    /// INSTANCE substitution: TLC leaves such a call to evaluation
    /// (`Liveness.astToLive`), so only its actuals carry the caller's context.
    fn recursive_leaf(&self, scope: &Scope, def: DefId) -> bool {
        !scope.has_substitutions() && self.model.evaluator.recursive_action_leaf(def)
    }

    /// The level to evaluate a recursive leaf's own body at. Only a proof that
    /// it is a state predicate makes it less than an action.
    fn leaf_level(&self, def: DefId) -> Level {
        self.model
            .evaluator
            .recursive_leaf_level(def)
            .unwrap_or(Level::Action)
    }

    /// The level of `expr` in `scope`, where a call in it that cannot be
    /// expanded is evaluated whole ([`dive_eval::Evaluator::scope_whole`]).
    fn whole(&self, expr: ExprId, scope: &Scope) -> Option<Level> {
        let whole = self.model.evaluator.scope_whole(scope, expr)?;
        Some(whole.level)
    }

    /// Whether a call of `def`, not a [`Self::recursive_leaf`], cannot be
    /// expanded because it is recursive.
    fn unexpanded(&self, def: DefId) -> bool {
        let ev = &self.model.evaluator;
        self.model.ir.def(def).std.is_none() && !ev.is_value_override(def) && ev.is_recursive(def)
    }

    /// Checks an operator that a call passes: whole, or by expanding it.
    fn operator_argument(
        &self,
        operator: &OpRef,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
    ) -> Result<(), TemporalError> {
        let ev = &self.model.evaluator;
        if ev.scope_whole_operator(scope, operator).is_some() {
            return Ok(());
        }
        self.operator_context(operator, scope, depth, steps)
    }

    /// Checks an argument of a call that applies an operator parameter: whole,
    /// or by expanding it.
    fn forwarded_argument(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
    ) -> Result<(), TemporalError> {
        if self.whole(expr, scope).is_some() {
            return Ok(());
        }
        self.forwarded_context(expr, scope, depth, steps)
    }

    fn checked_definition(&self, def: DefId) -> Result<DefId, TemporalError> {
        if self.model.ir.defs().get(def.index()).is_none() {
            return Err(TemporalError::bug("missing scoped temporal definition"));
        }
        let target = self.model.evaluator.redirected(def);
        if self.model.ir.defs().get(target.index()).is_none() {
            return Err(TemporalError::bug("missing redirected temporal definition"));
        }
        Ok(target)
    }

    // Resolve the original direct declaration independently of the planner.
    // Return only its lazy call scope; no analysis result is execution authority.
    fn configured_call(
        &self,
        expr: ExprId,
        scope: &Scope,
        constant: ConstId,
        args: &[Arg],
        depth: usize,
        steps: &mut usize,
    ) -> Result<(DefId, Scope), TemporalError> {
        let (def, called) = self.bind_configured_call(expr, scope, constant, args, depth, steps)?;
        for arg in args {
            let Arg::Expr { expr: actual, .. } = arg else {
                return Err(TemporalError::Unsupported(
                    "higher-order configured temporal argument".into(),
                ));
            };
            self.check_scoped_context_mode(*actual, scope, depth + 1, steps, true)?;
        }
        self.check_scoped_context_mode(
            self.model.ir.def(def).body,
            &called,
            depth + 1,
            steps,
            true,
        )?;
        Ok((def, called))
    }

    fn bind_configured_call(
        &self,
        expr: ExprId,
        scope: &Scope,
        constant: ConstId,
        args: &[Arg],
        depth: usize,
        steps: &mut usize,
    ) -> Result<(DefId, Scope), TemporalError> {
        *steps = steps.saturating_add(1);
        if depth > 256 || *steps > 100_000 || args.len() > 4096 {
            return Err(TemporalError::Unsupported(
                "configured temporal call bound".into(),
            ));
        }
        let ev = &self.model.evaluator;
        ev.validate_model_context(&self.model.ir, &self.model.names)
            .map_err(|error| TemporalError::Unsupported(error.to_string()))?;
        ev.validate_predicate(scope, expr)
            .map_err(TemporalError::from)?;
        let Some(ConstBinding::Def(def)) = ev.constant_binding(constant) else {
            return Err(TemporalError::Unsupported(
                "unbound/value-bound temporal atom operator".into(),
            ));
        };
        let def = self.checked_definition(def)?;
        let target = self.model.ir.def(def);
        if self
            .model
            .ir
            .node(target.body)
            .effects
            .contains(Effects::USES_ENABLED)
        {
            return Err(TemporalError::Unsupported(
                "configured ENABLED target".into(),
            ));
        }
        if target.scope != DefScope::TopLevel
            || target.recursive
            || target.std.is_some()
            || ev.is_value_override(def)
            || target.level > Level::Action
            || target.params.iter().any(|p| p.arity != 0)
        {
            return Err(TemporalError::Unsupported(
                "configured temporal atom operator target".into(),
            ));
        }
        let called = ev
            .scope_apply(scope, def, args)
            .map_err(TemporalError::from)?;
        Ok((def, called))
    }

    fn scoped_call(
        &self,
        scope: &Scope,
        def: DefId,
        args: &[Arg],
        depth: usize,
        steps: &mut usize,
    ) -> Result<Scope, TemporalError> {
        let ev = &self.model.evaluator;
        let def = self.checked_definition(def)?;
        let d = self.model.ir.def(def);
        if depth > 256
            || args.len() > 4096
            || ev.is_recursive(def)
            || d.std.is_some()
            || ev.is_value_override(def)
        {
            return Err(TemporalError::Unsupported(
                "recursive/overridden/higher-order or bounded temporal call".into(),
            ));
        }
        let mut constant = true;
        for arg in args {
            let Arg::Expr { expr, .. } = arg else {
                if let Arg::Op { op, .. } = arg {
                    self.operator_argument(op, scope, depth + 1, steps)?;
                }
                constant = false;
                continue;
            };
            let level = self.scoped_level(*expr, scope, depth + 1, steps)?;
            if level == Level::Temporal {
                if scope.has_substitutions() {
                    return Err(TemporalError::Unsupported(
                        "temporal argument inside INSTANCE context".into(),
                    ));
                }
                self.forwarded_context_mode(*expr, scope, depth + 1, steps, true)?;
            } else {
                self.check_scoped_context(*expr, scope, depth + 1, steps)?;
            }
            constant &= level == Level::Constant && !ev.scope_keeps_argument(scope, *expr);
        }
        if constant {
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                let Arg::Expr { expr, .. } = arg else {
                    return Err(TemporalError::Unsupported(
                        "operator temporal argument".into(),
                    ));
                };
                match ev.eval_scoped(scope, *expr, &St::constant()) {
                    Ok(value) => values.push(value),
                    Err(e) if e.is_analysis_only() => {
                        return ev
                            .scope_apply(scope, def, args)
                            .map_err(TemporalError::from);
                    }
                    Err(e) => {
                        return Err(TemporalError::evaluation(e, "constant temporal argument: "));
                    }
                }
            }
            ev.scope_call_values(scope, def, values)
                .map_err(TemporalError::from)
        } else {
            ev.scope_apply(scope, def, args)
                .map_err(TemporalError::from)
        }
    }

    /// What a call of an operator an instance substitutes applies.
    fn substituted_call(
        &self,
        scope: &Scope,
        decl: dive_ir::DeclId,
        args: &[Arg],
    ) -> Result<SubstitutedCall, TemporalError> {
        self.model
            .evaluator
            .scope_substituted_call(scope, decl, args)
            .map_err(TemporalError::from)
    }

    fn operator_context(
        &self,
        operator: &OpRef,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
    ) -> Result<(), TemporalError> {
        *steps = steps.saturating_add(1);
        let mut remaining = 100_000_usize.saturating_sub(*steps);
        let native =
            self.model
                .evaluator
                .scope_native_operator_analysis(scope, operator, &mut remaining);
        *steps = 100_000 - remaining;
        let (def, analysis) = if native.map_err(TemporalError::from)?.is_some() {
            (None, scope.clone())
        } else {
            let (def, analysis) = self
                .model
                .evaluator
                .scope_operator_analysis(scope, operator)
                .map_err(TemporalError::from)?
                .ok_or_else(|| {
                    TemporalError::Unsupported(
                        "opaque/recursive/higher-order operator capture".into(),
                    )
                })?;
            (Some(def), analysis)
        };
        let mut remaining = 100_000_usize.saturating_sub(*steps);
        let captures = self
            .model
            .evaluator
            .scope_operator_captures(&analysis, &mut remaining);
        *steps = 100_000 - remaining;
        let captures = captures
            .map_err(TemporalError::from)?
            .ok_or_else(|| TemporalError::Unsupported("opaque captured operator context".into()))?;
        for (body, captured) in captures {
            self.forwarded_context(body, &captured, depth + 1, steps)?;
        }
        if let Some(def) = def {
            self.forwarded_context(self.model.ir.def(def).body, &analysis, depth + 1, steps)?;
        }
        Ok(())
    }

    // Independently prove the original scoped native call, never a planner
    // annotation or an invented native user body.
    fn native_parameter(
        &self,
        scope: &Scope,
        local: dive_ir::LocalRef,
        args: &[Arg],
        depth: usize,
        steps: &mut usize,
    ) -> Result<Option<Level>, TemporalError> {
        let mut remaining = 100_000_usize.saturating_sub(*steps);
        let native = self.model.evaluator.scope_native_operator_analysis(
            scope,
            &OpRef::Param(local),
            &mut remaining,
        );
        *steps = 100_000 - remaining;
        let Some(native) = native.map_err(TemporalError::from)? else {
            return Ok(None);
        };
        if i32::try_from(args.len()).ok() != Some(native.java_arity()) {
            return Err(TemporalError::Unsupported(
                "native operator argument arity".into(),
            ));
        }
        self.operator_context(&OpRef::Param(local), scope, depth + 1, steps)?;
        let mut level = Level::Constant;
        for arg in args {
            let Arg::Expr { expr, .. } = arg else {
                return Err(TemporalError::Unsupported(
                    "native higher-order argument".into(),
                ));
            };
            self.forwarded_context(*expr, scope, depth + 1, steps)?;
            let actual = self.scoped_level(*expr, scope, depth + 1, steps)?;
            if actual > Level::State {
                return Err(TemporalError::Unsupported(
                    "native action/temporal argument".into(),
                ));
            }
            level = level.max(actual);
        }
        Ok(Some(level))
    }

    /// The body that `expr`, applying the operator parameter `local`, runs, or
    /// `None` for an operator that is not expanded: the call is evaluated whole.
    fn parameter_call(
        &self,
        expr: ExprId,
        scope: &Scope,
        local: dive_ir::LocalRef,
        args: &[Arg],
        depth: usize,
        steps: &mut usize,
    ) -> Result<Option<(DefId, Scope)>, TemporalError> {
        let operator = OpRef::Param(local);
        let expanded = self
            .model
            .evaluator
            .scope_operator_analysis(scope, &operator)
            .map_err(TemporalError::from)?;
        if expanded.is_none() && self.whole(expr, scope).is_some() {
            return Ok(None);
        }
        self.operator_argument(&operator, scope, depth + 1, steps)?;
        for arg in args {
            let Arg::Expr { expr, .. } = arg else {
                return Err(TemporalError::Unsupported(
                    "higher-order operator actual".into(),
                ));
            };
            self.forwarded_argument(*expr, scope, depth + 1, steps)?;
        }
        self.model
            .evaluator
            .scope_apply_param(scope, local, args)
            .ok_or_else(|| TemporalError::Unsupported("opaque operator parameter".into()))?
            .map(Some)
            .map_err(TemporalError::from)
    }

    fn forwarded_context(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
    ) -> Result<(), TemporalError> {
        self.forwarded_context_mode(expr, scope, depth, steps, false)
    }

    // Independently retain queries only in a first-order temporal expression
    // actual. Captures/native/provider paths keep query-free inspection, and
    // actual query or data leaves still pass their original independent guards.
    // Admission proof for a temporal expression argument. Keep its lexical
    // scope; do not force it as a constant or trust a formal's static level.
    // This walk does not interpret temporal truth or materialize binders.
    #[allow(
        clippy::too_many_lines,
        reason = "explicit retained temporal context admission and refusal paths"
    )]
    fn forwarded_context_mode(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
        temporal_actual: bool,
    ) -> Result<(), TemporalError> {
        let mut todo = vec![(expr, scope.clone(), depth)];
        while let Some((e, sc, depth)) = todo.pop() {
            *steps = steps.saturating_add(1);
            if depth > 256 || *steps > 100_000 {
                return Err(TemporalError::Unsupported(
                    "forwarded temporal context resource bound".into(),
                ));
            }
            let ir = &self.model.ir;
            let ev = &self.model.evaluator;
            let n = ir
                .nodes()
                .get(e.index())
                .ok_or_else(|| TemporalError::bug("missing forwarded temporal expression"))?;
            if n.effects.intersects(Effects::IMPURE | Effects::LIVE_TLCGET)
                || ev.scope_shares_side_effects(&sc)
            {
                return Err(TemporalError::Unsupported(
                    "effectful forwarded temporal context".into(),
                ));
            }
            if !temporal_actual && n.effects.contains(Effects::USES_ENABLED) {
                return Err(TemporalError::Unsupported(
                    "ENABLED in forwarded operator capture".into(),
                ));
            }
            match &n.expr {
                Expr::Unbound(_) | Expr::Unevaluable(_) => {
                    return Err(TemporalError::Unsupported(
                        "unbound/unevaluable operator capture".into(),
                    ));
                }
                Expr::Local(r) => match ev.scope_slot(&sc, *r) {
                    SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant => {
                        continue;
                    }
                    SlotView::Lazy(body, inner) => {
                        todo.push((body, inner, depth + 1));
                        continue;
                    }
                    _ => {
                        return Err(TemporalError::Unsupported(
                            "opaque forwarded temporal local".into(),
                        ));
                    }
                },
                Expr::SubstRef { decl, primed } => match ev
                    .scope_substitution(&sc, *decl, &St::constant(), *primed)
                    .map_err(TemporalError::from)?
                {
                    Some(
                        SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant,
                    ) => continue,
                    Some(SlotView::Lazy(body, inner)) => {
                        todo.push((body, inner, depth + 1));
                        continue;
                    }
                    None => {
                        if let Some(pred) = self.declaration_fallback(&sc, *decl)? {
                            todo.push((pred.expr, pred.scope, depth + 1));
                        }
                        continue;
                    }
                    _ => {
                        return Err(TemporalError::Unsupported(
                            "opaque forwarded temporal substitution".into(),
                        ));
                    }
                },
                Expr::Let { body, .. } => {
                    todo.push((
                        *body,
                        ev.scope_let(&sc, e).map_err(TemporalError::from)?,
                        depth + 1,
                    ));
                    continue;
                }
                Expr::Subst { body, bindings } => {
                    substitution_is_pure(self.model, &sc, bindings)?;
                    todo.push((
                        *body,
                        ev.scope_subst(&sc, e).map_err(TemporalError::from)?,
                        depth + 1,
                    ));
                    continue;
                }
                Expr::Quant { body, .. }
                | Expr::FcnCons { body, .. }
                | Expr::SetMap { expr: body, .. }
                | Expr::SetFilter { pred: body, .. } => {
                    let inner = ev
                        .scope_binder_analysis(&sc, e)
                        .map_err(TemporalError::from)?;
                    for c in n.expr.children() {
                        todo.push((
                            c,
                            if c == *body {
                                inner.clone()
                            } else {
                                sc.clone()
                            },
                            depth + 1,
                        ));
                    }
                    continue;
                }
                _ => {}
            }
            let call = match &n.expr {
                Expr::Def(d) => Some((OpRef::Def(*d), &[][..])),
                Expr::Apply { callee, args } => Some((callee.clone(), args.as_ref())),
                _ => None,
            };
            if let Some((op, args)) = call {
                for arg in args {
                    if let Arg::Op { op, .. } = arg {
                        self.operator_argument(op, &sc, depth + 1, steps)?;
                    }
                }
                let op = match op {
                    OpRef::Subst(decl) => match self.substituted_call(&sc, decl, args)? {
                        SubstitutedCall::Standard(op) => OpRef::Std(op),
                        SubstitutedCall::Builtin(op) => OpRef::Builtin(op),
                        SubstitutedCall::Constant(constant) => OpRef::Const(constant),
                        SubstitutedCall::Recursive(_) => {
                            todo.extend(actuals(args).map(|arg| (arg, sc.clone(), depth + 1)));
                            continue;
                        }
                        SubstitutedCall::Definition(def, called) => {
                            todo.extend(actuals(args).map(|arg| (arg, sc.clone(), depth + 1)));
                            todo.push((ir.def(def).body, called, depth + 1));
                            continue;
                        }
                    },
                    op => op,
                };
                match op {
                    OpRef::Param(local) => {
                        if self
                            .native_parameter(&sc, local, args, depth + 1, steps)?
                            .is_some()
                        {
                            continue;
                        }
                        if let Some((def, called)) =
                            self.parameter_call(e, &sc, local, args, depth + 1, steps)?
                        {
                            todo.push((ir.def(def).body, called, depth + 1));
                        }
                        continue;
                    }
                    OpRef::Def(d) => {
                        let d = self.checked_definition(d)?;
                        let def = ir.def(d);
                        if self.unexpanded(d) && self.whole(e, &sc).is_some() {
                            continue;
                        }
                        if ev.is_recursive(d) || ev.is_value_override(d) {
                            return Err(TemporalError::Unsupported(
                                "recursive/overridden forwarded temporal call".into(),
                            ));
                        }
                        if def.std.is_none() {
                            todo.push((
                                def.body,
                                ev.scope_apply(&sc, d, args).map_err(TemporalError::from)?,
                                depth + 1,
                            ));
                            continue;
                        }
                        if def.std.is_some_and(|op| {
                            op.impure()
                                || matches!(
                                    op.support(),
                                    dive_ir::StdSupport::Io | dive_ir::StdSupport::Introspection
                                )
                        }) {
                            return Err(TemporalError::Unsupported(
                                "native callback operator capture".into(),
                            ));
                        }
                        if def.std == Some(StdOp::TlcTLCGet) {
                            return Err(TemporalError::Unsupported(
                                "checker introspection in temporal argument".into(),
                            ));
                        }
                    }
                    OpRef::Std(op)
                        if op.impure()
                            || matches!(
                                op.support(),
                                dive_ir::StdSupport::Io | dive_ir::StdSupport::Introspection
                            ) =>
                    {
                        return Err(TemporalError::Unsupported(
                            "native callback operator capture".into(),
                        ));
                    }
                    OpRef::Std(StdOp::TlcTLCGet) | OpRef::Const(_) | OpRef::Subst(_) => {
                        return Err(TemporalError::Unsupported(
                            "opaque/checker forwarded temporal operator".into(),
                        ));
                    }
                    _ => {}
                }
            }
            todo.extend(
                n.expr
                    .children()
                    .into_iter()
                    .map(|c| (c, sc.clone(), depth + 1)),
            );
        }
        Ok(())
    }

    // Check actual argument contexts independently of planner annotations.
    fn scoped_level(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
    ) -> Result<Level, TemporalError> {
        self.scoped_level_mode(expr, scope, depth, steps, false)
    }

    fn scoped_level_mode(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
        query_state: bool,
    ) -> Result<Level, TemporalError> {
        *steps = steps.saturating_add(1);
        if depth > 256 || *steps > 100_000 {
            return Err(TemporalError::Unsupported(
                "scoped temporal level resource bound".into(),
            ));
        }
        if let Some(level) = self.levels.get(self.model, expr, query_state, scope) {
            return Ok(level);
        }
        let level = self.compute_scoped_level(expr, scope, depth, steps, query_state)?;
        self.levels
            .remember(expr, query_state, scope.clone(), level);
        Ok(level)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "independent scoped level resolution and explicit refusal paths"
    )]
    fn compute_scoped_level(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
        query_state: bool,
    ) -> Result<Level, TemporalError> {
        let ev = &self.model.evaluator;
        let ir = &self.model.ir;
        let node = ir
            .nodes()
            .get(expr.index())
            .ok_or_else(|| TemporalError::bug("missing scoped temporal expression"))?;
        // Routing only: the query operand is an inner successor namespace.
        // Existing level callers keep their original conservative traversal.
        if query_state && matches!(node.expr, Expr::Enabled(_)) {
            return Ok(Level::State);
        }
        match &node.expr {
            Expr::Prime(body) => {
                return Ok(
                    if self.scoped_level_mode(*body, scope, depth + 1, steps, query_state)?
                        == Level::Constant
                    {
                        Level::Constant
                    } else {
                        Level::Action
                    },
                );
            }

            Expr::Builtin {
                op:
                    dive_ir::BuiltinOp::Always
                    | dive_ir::BuiltinOp::Eventually
                    | dive_ir::BuiltinOp::LeadsTo,
                ..
            }
            | Expr::Always(_)
            | Expr::Eventually(_)
            | Expr::LeadsTo(_, _)
            | Expr::WhilePlus(_, _)
            | Expr::Wf { .. }
            | Expr::Sf { .. }
            | Expr::TemporalQuant { .. } => return Ok(Level::Temporal),
            Expr::Builtin {
                op: dive_ir::BuiltinOp::Prime | dive_ir::BuiltinOp::Unchanged,
                ..
            }
            | Expr::Var { primed: true, .. }
            | Expr::Unchanged(_)
            | Expr::StepAngle { .. }
            | Expr::StepBox { .. } => return Ok(Level::Action),

            Expr::Apply {
                callee: OpRef::Const(constant),
                args,
            } => {
                let (def, called) =
                    self.configured_call(expr, scope, *constant, args, depth + 1, steps)?;
                return self.scoped_level_mode(
                    ir.def(def).body,
                    &called,
                    depth + 1,
                    steps,
                    query_state,
                );
            }
            Expr::Apply {
                callee: OpRef::Subst(decl),
                args,
            } => {
                let (def, called) = match self.substituted_call(scope, *decl, args)? {
                    call @ (SubstitutedCall::Standard(_)
                    | SubstitutedCall::Builtin(_)
                    | SubstitutedCall::Recursive(_)) => {
                        let mut level = match call {
                            SubstitutedCall::Recursive(level) => level,
                            _ => Level::Constant,
                        };
                        for arg in actuals(args) {
                            level = level.max(self.scoped_level_mode(
                                arg,
                                scope,
                                depth + 1,
                                steps,
                                query_state,
                            )?);
                        }
                        return Ok(level);
                    }
                    SubstitutedCall::Constant(constant) => {
                        self.configured_call(expr, scope, constant, args, depth + 1, steps)?
                    }
                    SubstitutedCall::Definition(def, called) => (def, called),
                };
                return self.scoped_level_mode(
                    ir.def(def).body,
                    &called,
                    depth + 1,
                    steps,
                    query_state,
                );
            }
            Expr::Apply {
                callee: OpRef::Param(local),
                args,
            } => {
                if let Some(level) = self.native_parameter(scope, *local, args, depth + 1, steps)? {
                    return Ok(level);
                }
                let Some((def, called)) =
                    self.parameter_call(expr, scope, *local, args, depth + 1, steps)?
                else {
                    return self.whole(expr, scope).ok_or_else(|| {
                        TemporalError::Unsupported("opaque operator parameter".into())
                    });
                };
                return self.scoped_level_mode(
                    ir.def(def).body,
                    &called,
                    depth + 1,
                    steps,
                    query_state,
                );
            }
            Expr::Subst { body, bindings } => {
                substitution_is_pure(self.model, scope, bindings)?;
                let sc = ev.scope_subst(scope, expr).map_err(TemporalError::from)?;
                return self.scoped_level_mode(*body, &sc, depth + 1, steps, query_state);
            }
            Expr::SubstRef { decl, primed } => {
                let level = match ev
                    .scope_substitution(scope, *decl, &St::constant(), *primed)
                    .map_err(TemporalError::from)?
                {
                    Some(SlotView::Value(_) | SlotView::AnalysisConstant) => Level::Constant,
                    Some(SlotView::AnalysisBound) => Level::State,
                    Some(SlotView::Lazy(e, sc)) => {
                        self.scoped_level_mode(e, &sc, depth + 1, steps, query_state)?
                    }
                    None => match self.declaration_fallback(scope, *decl)? {
                        Some(pred) => self.scoped_level_mode(
                            pred.expr,
                            &pred.scope,
                            depth + 1,
                            steps,
                            query_state,
                        )?,
                        None if ir.decl(*decl).variable => Level::State,
                        None => Level::Constant,
                    },
                    _ => {
                        return Err(TemporalError::Unsupported(
                            "opaque substituted level".into(),
                        ));
                    }
                };
                return Ok(if *primed && level != Level::Constant {
                    Level::Action
                } else {
                    level
                });
            }
            Expr::Let { body, .. } => {
                let sc = ev.scope_let(scope, expr).map_err(TemporalError::from)?;
                return self.scoped_level_mode(*body, &sc, depth + 1, steps, query_state);
            }
            Expr::Local(r) => {
                return match ev.scope_slot(scope, *r) {
                    SlotView::Value(_) | SlotView::AnalysisConstant => Ok(Level::Constant),
                    SlotView::AnalysisBound => Ok(Level::State),
                    SlotView::Lazy(e, sc) => {
                        self.scoped_level_mode(e, &sc, depth + 1, steps, query_state)
                    }
                    _ => Err(TemporalError::Unsupported(
                        "opaque scoped temporal level".into(),
                    )),
                };
            }
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => {
                let leaf = self.recursive_leaf(scope, *d);
                let d = self.checked_definition(*d)?;
                if leaf {
                    // Its body reaches no substitution, so its own level is
                    // static; the actuals carry the caller's context.
                    let mut level = self.leaf_level(d);
                    for arg in args {
                        let actual = match arg {
                            Arg::Expr { expr, .. } => expr,
                            Arg::Op { op, .. } => {
                                self.operator_context(op, scope, depth + 1, steps)?;
                                continue;
                            }
                        };
                        level = level.max(self.scoped_level_mode(
                            *actual,
                            scope,
                            depth + 1,
                            steps,
                            query_state,
                        )?);
                    }
                    return Ok(level);
                }
                if self.unexpanded(d)
                    && let Some(level) = self.whole(expr, scope)
                {
                    return Ok(level);
                }
                if ir.def(d).std.is_none() && !ev.is_value_override(d) {
                    let sc = self.scoped_call(scope, d, args, depth + 1, steps)?;
                    return self.scoped_level_mode(
                        ir.def(d).body,
                        &sc,
                        depth + 1,
                        steps,
                        query_state,
                    );
                }
            }
            Expr::Def(d) => {
                let leaf = self.recursive_leaf(scope, *d);
                let d = self.checked_definition(*d)?;
                if leaf {
                    return Ok(self.leaf_level(d));
                }
                if ir.def(d).std.is_none() && !ev.is_value_override(d) {
                    let sc = self.scoped_call(scope, d, &[], depth + 1, steps)?;
                    return self.scoped_level_mode(
                        ir.def(d).body,
                        &sc,
                        depth + 1,
                        steps,
                        query_state,
                    );
                }
            }
            Expr::Quant { body, .. } if node.level != Level::Temporal => {
                let (scopes, domain_level) =
                    self.predicate_scopes(expr, scope, depth + 1, steps, query_state)?;
                let mut level = node.level.max(domain_level);
                for sc in scopes {
                    level = level.max(self.scoped_level_mode(
                        *body,
                        &sc,
                        depth + 1,
                        steps,
                        query_state,
                    )?);
                }
                return Ok(level);
            }
            Expr::SetMap { expr: body, .. }
            | Expr::SetFilter { pred: body, .. }
            | Expr::FcnCons { body, .. }
            | Expr::RecFcn { body, .. } => {
                let (scopes, domain_level) =
                    self.predicate_scopes(expr, scope, depth + 1, steps, query_state)?;
                let mut level = node.level.max(domain_level);
                for sc in scopes {
                    level = level.max(self.scoped_level_mode(
                        *body,
                        &sc,
                        depth + 1,
                        steps,
                        query_state,
                    )?);
                }
                return Ok(level);
            }
            _ => {}
        }
        if node.level == Level::Temporal {
            return Ok(Level::Temporal);
        }
        if let Expr::Apply { callee, args } = &node.expr {
            let mut work = 100_000_usize.saturating_sub(*steps);
            let search = match ev.scope_collection_predicate(scope, callee, args, &mut work) {
                Ok(search) => search,
                Err(error) => {
                    return self
                        .whole(expr, scope)
                        .ok_or_else(|| TemporalError::from(error));
                }
            };
            if let Some((sequence, bodies)) = search {
                *steps = 100_000 - work;
                let mut level = node.level.max(self.scoped_level_mode(
                    sequence,
                    scope,
                    depth + 1,
                    steps,
                    query_state,
                )?);
                for (body, captured) in bodies {
                    let callback_level =
                        self.scoped_level_mode(body, &captured, depth + 1, steps, query_state)?;
                    if callback_level > Level::Action {
                        return Err(TemporalError::Unsupported(
                            "SelectSeq temporal callback".into(),
                        ));
                    }
                    level = level.max(callback_level);
                }
                return Ok(level);
            }
            // An operator argument is no child expression.
            if args.iter().any(|arg| matches!(arg, Arg::Op { .. }))
                && let Some(level) = self.whole(expr, scope)
            {
                return Ok(level);
            }
        }
        let mut level = node.level;
        for child in node.expr.children() {
            level =
                level.max(self.scoped_level_mode(child, scope, depth + 1, steps, query_state)?);
        }
        Ok(level)
    }

    // Analysis binds pure unknowns; evaluation always uses the original scope.
    fn predicate_scopes(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
        query_state: bool,
    ) -> Result<(Vec<Scope>, Level), TemporalError> {
        let bounds: &[dive_ir::Bound] = match self.model.ir.expr(expr) {
            Expr::Quant { bounds, .. }
            | Expr::SetMap { bounds, .. }
            | Expr::FcnCons { bounds, .. }
            | Expr::RecFcn { bounds, .. } => bounds,
            Expr::SetFilter { bound, .. } => std::slice::from_ref(bound),
            _ => {
                return Err(TemporalError::Unsupported(
                    "predicate scopes require a binder".into(),
                ));
            }
        };
        let mut domain_level = Level::Constant;
        for bound in bounds {
            let dom = bound
                .domain
                .ok_or_else(|| TemporalError::Unsupported("unbounded predicate domain".into()))?;
            let level = self.scoped_level_mode(dom, scope, depth + 1, steps, query_state)?;
            let edge_binder = !matches!(self.model.ir.expr(expr), Expr::RecFcn { .. });
            if level > Level::State && !(edge_binder && level == Level::Action) {
                return Err(TemporalError::Unsupported(
                    "action/temporal predicate domain".into(),
                ));
            }
            self.check_scoped_context(dom, scope, depth + 1, steps)?;
            domain_level = domain_level.max(level);
        }
        if domain_level == Level::Constant
            && !matches!(self.model.ir.expr(expr), Expr::RecFcn { .. })
        {
            return self
                .model
                .evaluator
                .scope_constant_binder_analysis(scope, expr)
                .map(|sc| (vec![sc], domain_level))
                .map_err(TemporalError::from);
        }
        if matches!(self.model.ir.expr(expr), Expr::RecFcn { .. }) {
            domain_level = domain_level.max(Level::State);
        }
        if let Expr::RecFcn { body, .. } = self.model.ir.expr(expr) {
            let analysis = self
                .model
                .evaluator
                .scope_binder_analysis(scope, expr)
                .map_err(TemporalError::from)?;
            if self.scoped_level(*body, &analysis, depth + 1, steps)? > Level::State {
                return Err(TemporalError::Unsupported(
                    "action/temporal recursive function capture".into(),
                ));
            }
        }
        self.model
            .evaluator
            .scope_binder_analysis(scope, expr)
            .map(|sc| (vec![sc], domain_level))
            .map_err(TemporalError::from)
    }

    fn finite_scopes(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
    ) -> Result<Vec<Scope>, TemporalError> {
        let bounds: &[dive_ir::Bound] = match self.model.ir.expr(expr) {
            Expr::Quant { bounds, .. }
            | Expr::SetMap { bounds, .. }
            | Expr::FcnCons { bounds, .. }
            | Expr::RecFcn { bounds, .. } => bounds,
            Expr::SetFilter { bound, .. } => std::slice::from_ref(bound),
            _ => {
                return Err(TemporalError::Unsupported(
                    "finite scopes require a finite binder".into(),
                ));
            }
        };
        for bound in bounds {
            let Some(dom) = bound.domain else {
                return Err(TemporalError::Unsupported(
                    "unbounded predicate quantifier".into(),
                ));
            };
            if self.scoped_level(dom, scope, depth + 1, steps)? != Level::Constant {
                return Err(TemporalError::Unsupported(
                    "nonconstant predicate quantifier domain".into(),
                ));
            }
            self.check_scoped_context(dom, scope, depth + 1, steps)?;
        }
        self.model
            .evaluator
            .scope_bindings_bounded(scope, expr, &St::constant(), 4096)
            .map_err(|e| TemporalError::evaluation(e, "temporal quantifier bindings: "))
    }

    fn check_native(op: Option<StdOp>) -> Result<(), TemporalError> {
        if op == Some(StdOp::TlcTLCGet) {
            return Err(TemporalError::Unsupported(
                "TLCGet: checker introspection is not a function of a lasso".into(),
            ));
        }
        Ok(())
    }

    fn check_atom_context(&self, expr: ExprId, scope: &Scope) -> Result<(), TemporalError> {
        self.check_scoped_context_mode(expr, scope, 0, &mut 0, false)
    }

    fn check_scoped_context(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
    ) -> Result<(), TemporalError> {
        self.check_scoped_context_mode(expr, scope, depth, steps, false)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "independent scoped walk; inspection mode never evaluates unused binder domains"
    )]
    fn check_scoped_context_mode(
        &self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        steps: &mut usize,
        inspect_only: bool,
    ) -> Result<(), TemporalError> {
        // ExprId alone is not a context: inspect each distinct application.
        let mut todo = vec![(expr, scope.clone(), depth)];
        let mut entered: Vec<(ExprId, Scope, usize)> = Vec::new();
        loop {
            // When the work stack returns to its previous size, all descendants
            // succeeded. Refusals and in-progress ancestors never produce a hit.
            while let Some((finished, sc, _)) =
                entered.pop_if(|(_, _, pending)| *pending == todo.len())
            {
                self.contexts.remember(finished, inspect_only, sc, ());
            }
            let Some((e, scope, depth)) = todo.pop() else {
                break;
            };
            if self
                .contexts
                .get(self.model, e, inspect_only, &scope)
                .is_some()
            {
                continue;
            }
            entered.push((e, scope.clone(), todo.len()));
            *steps = steps.saturating_add(1);
            if depth > 256 || *steps > 100_000 {
                return Err(TemporalError::Unsupported(
                    "scoped temporal purity resource bound".into(),
                ));
            }
            let ev = &self.model.evaluator;
            let ir = &self.model.ir;
            let meta = ir
                .nodes()
                .get(e.index())
                .ok_or_else(|| TemporalError::bug("missing scoped periodic expression"))?;
            if ev.source_may_have_effects(e)
                || meta.effects.intersects(Effects::TEMPORAL)
                || ev.scope_shares_side_effects(&scope)
            {
                return Err(TemporalError::Unsupported(
                    "effectful/temporal operand in periodic predicate".into(),
                ));
            }
            match &meta.expr {
                Expr::StepBox { action, sub } | Expr::StepAngle { action, sub } => {
                    todo.push((*action, scope.clone(), depth + 1));
                    todo.push((*sub, scope.clone(), depth + 1));
                    continue;
                }
                Expr::Enabled(action) => {
                    todo.push((*action, scope.clone(), depth + 1));
                    continue;
                }
                Expr::Not(body) | Expr::Selected(body) | Expr::Label { body, .. } => {
                    todo.push((*body, scope.clone(), depth + 1));
                    continue;
                }
                Expr::Junction { items, .. } => {
                    todo.extend(items.iter().map(|item| (*item, scope.clone(), depth + 1)));
                    continue;
                }
                Expr::Cdot(first, second) => {
                    if ev.options().action_composition != dive_eval::ActionComposition::Tla {
                        return Err(TemporalError::Unsupported(
                            crate::COMPOSITION_UNSUPPORTED.to_owned(),
                        ));
                    }
                    todo.push((*first, scope.clone(), depth + 1));
                    todo.push((*second, scope.clone(), depth + 1));
                    continue;
                }
                Expr::Let { body, .. } => {
                    let sc = ev.scope_let(&scope, e).map_err(TemporalError::from)?;
                    todo.push((*body, sc, depth + 1));
                    continue;
                }
                Expr::Quant { body, .. }
                | Expr::SetMap { expr: body, .. }
                | Expr::SetFilter { pred: body, .. }
                | Expr::FcnCons { body, .. } => {
                    if inspect_only {
                        let sc = ev
                            .scope_binder_analysis(&scope, e)
                            .map_err(TemporalError::from)?;
                        todo.extend(meta.expr.children().into_iter().map(|child| {
                            (
                                child,
                                if child == *body {
                                    sc.clone()
                                } else {
                                    scope.clone()
                                },
                                depth + 1,
                            )
                        }));
                    } else {
                        let (scopes, _) =
                            self.predicate_scopes(e, &scope, depth + 1, steps, false)?;
                        todo.extend(scopes.into_iter().map(|sc| (*body, sc, depth + 1)));
                    }
                    continue;
                }
                Expr::RecFcn { .. } if inspect_only => {
                    return Err(TemporalError::Unsupported(
                        "recursive function in configured temporal argument".into(),
                    ));
                }
                Expr::RecFcn { body, .. } => {
                    let (scopes, _) = self.predicate_scopes(e, &scope, depth + 1, steps, false)?;
                    todo.extend(scopes.into_iter().map(|sc| (*body, sc, depth + 1)));
                    continue;
                }
                Expr::Local(r) => match ev.scope_slot(&scope, *r) {
                    SlotView::Function(_) if inspect_only => {
                        return Err(TemporalError::Unsupported(
                            "recursive function in configured temporal context".into(),
                        ));
                    }
                    SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant => {}
                    SlotView::Lazy(e, sc) => {
                        todo.push((e, sc, depth + 1));
                        continue;
                    }
                    _ => {
                        return Err(TemporalError::Unsupported(
                            "opaque scoped atom in temporal validation".into(),
                        ));
                    }
                },
                Expr::Subst { body, bindings } => {
                    if inspect_only
                        && bindings.iter().any(|binding| {
                            matches!(
                                binding.value,
                                Arg::Expr {
                                    pass: dive_ir::Pass::Strict,
                                    ..
                                }
                            )
                        })
                    {
                        return Err(TemporalError::Unsupported(
                            "eager substitution in configured temporal argument".into(),
                        ));
                    }
                    substitution_is_pure(self.model, &scope, bindings)?;
                    let sc = ev.scope_subst(&scope, e).map_err(TemporalError::from)?;
                    todo.push((*body, sc, depth + 1));
                    continue;
                }
                Expr::SubstRef { decl, primed } => match ev
                    .scope_substitution(&scope, *decl, &St::constant(), *primed)
                    .map_err(TemporalError::from)?
                {
                    Some(
                        SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant,
                    ) => {}
                    Some(SlotView::Lazy(body, sc)) => {
                        todo.push((body, sc, depth + 1));
                        continue;
                    }
                    None => {
                        if let Some(pred) = self.declaration_fallback(&scope, *decl)? {
                            todo.push((pred.expr, pred.scope, depth + 1));
                        }
                    }
                    _ => {
                        return Err(TemporalError::Unsupported(
                            "opaque substituted predicate atom".into(),
                        ));
                    }
                },
                Expr::Const(c) => {
                    if let Some(pred) = self.constant_context(&scope, *c)? {
                        todo.push((pred.expr, pred.scope, depth + 1));
                    }
                }
                _ => {}
            }
            let call = match &meta.expr {
                Expr::Def(d) => Some((OpRef::Def(*d), &[][..])),
                Expr::Apply { callee, args } => Some((callee.clone(), args.as_ref())),
                _ => None,
            };
            if let Some((op, args)) = call {
                let op = match op {
                    OpRef::Subst(decl) => match self.substituted_call(&scope, decl, args)? {
                        SubstitutedCall::Standard(op) => OpRef::Std(op),
                        SubstitutedCall::Builtin(op) => OpRef::Builtin(op),
                        SubstitutedCall::Constant(constant) => OpRef::Const(constant),
                        SubstitutedCall::Recursive(_) => {
                            todo.extend(actuals(args).map(|arg| (arg, scope.clone(), depth + 1)));
                            continue;
                        }
                        SubstitutedCall::Definition(def, called) => {
                            todo.extend(actuals(args).map(|arg| (arg, scope.clone(), depth + 1)));
                            todo.push((ir.def(def).body, called, depth + 1));
                            continue;
                        }
                    },
                    op => op,
                };
                let standard = match op.clone() {
                    OpRef::Std(s) => Some(s),
                    OpRef::Def(d) => {
                        let leaf = self.recursive_leaf(&scope, d);
                        let d = self.checked_definition(d)?;
                        let def = ir.def(d);
                        if !leaf && self.unexpanded(d) && self.whole(e, &scope).is_some() {
                            continue;
                        }
                        if !ev.is_value_override(d) && def.std.is_none() {
                            let sc = if inspect_only {
                                if ev.is_recursive(d)
                                    || args.iter().any(|arg| matches!(arg, Arg::Op { .. }))
                                {
                                    return Err(TemporalError::Unsupported(
                                        "recursive/higher-order configured argument".into(),
                                    ));
                                }
                                todo.extend(args.iter().filter_map(|arg| match arg {
                                    Arg::Expr { expr, .. } => {
                                        Some((*expr, scope.clone(), depth + 1))
                                    }
                                    Arg::Op { .. } => None,
                                }));
                                ev.scope_apply(&scope, d, args)
                                    .map_err(TemporalError::from)?
                            } else if leaf {
                                // A recursive leaf is evaluated whole; only
                                // its actuals are checked.
                                for arg in args {
                                    match arg {
                                        Arg::Expr { expr, .. } => {
                                            todo.push((*expr, scope.clone(), depth + 1));
                                        }
                                        Arg::Op { op, .. } => {
                                            self.operator_context(op, &scope, depth + 1, steps)?;
                                        }
                                    }
                                }
                                continue;
                            } else {
                                self.scoped_call(&scope, d, args, depth + 1, steps)?
                            };
                            todo.push((def.body, sc, depth + 1));
                            continue;
                        }
                        if ev.is_value_override(d) {
                            None
                        } else {
                            def.std
                        }
                    }
                    OpRef::Param(local) => {
                        if inspect_only {
                            return Err(TemporalError::Unsupported(
                                "operator parameter in configured temporal argument".into(),
                            ));
                        }
                        if self
                            .native_parameter(&scope, local, args, depth + 1, steps)?
                            .is_some()
                        {
                            continue;
                        }
                        if let Some((def, called)) =
                            self.parameter_call(e, &scope, local, args, depth + 1, steps)?
                        {
                            todo.push((ir.def(def).body, called, depth + 1));
                        }
                        continue;
                    }
                    OpRef::Const(constant) if inspect_only => {
                        // Schedule strict inspection of the target and actual arguments on
                        // this work stack. A configured cycle must reach the source depth
                        // bound without recursively creating a context walker per application.
                        let (def, called) =
                            self.bind_configured_call(e, &scope, constant, args, depth + 1, steps)?;
                        todo.push((ir.def(def).body, called, depth + 2));
                        for arg in args.iter().rev() {
                            let Arg::Expr { expr: actual, .. } = arg else {
                                return Err(TemporalError::Unsupported(
                                    "higher-order configured temporal argument".into(),
                                ));
                            };
                            todo.push((*actual, scope.clone(), depth + 2));
                        }
                        continue;
                    }
                    OpRef::Const(constant) => {
                        let (def, called) =
                            self.configured_call(e, &scope, constant, args, depth + 1, steps)?;
                        todo.push((ir.def(def).body, called, depth + 1));
                        continue;
                    }
                    _ => None,
                };
                if !reads_composition(ir, standard, args) {
                    Self::check_native(standard)?;
                }
                if args.iter().any(|arg| matches!(arg, Arg::Op { .. }))
                    && self.whole(e, &scope).is_some()
                {
                    continue;
                }
                if inspect_only && args.iter().any(|arg| matches!(arg, Arg::Op { .. })) {
                    return Err(TemporalError::Unsupported(
                        "higher-order configured temporal argument".into(),
                    ));
                }
                if matches!(
                    standard,
                    Some(StdOp::SequencesSelectSeq | StdOp::FiniteSetsExtQuantify)
                ) {
                    let mut work = 100_000_usize.saturating_sub(*steps);
                    let (sequence, bodies) = ev
                        .scope_collection_predicate(&scope, &op, args, &mut work)
                        .map_err(TemporalError::from)?
                        .ok_or_else(|| {
                            TemporalError::Unsupported("SelectSeq callback context/level".into())
                        })?;
                    *steps = 100_000 - work;
                    for (body, captured) in bodies {
                        // Each original captured body is checked for its actual
                        // level and queued for the ordinary pure-source walk.
                        if self.scoped_level(body, &captured, depth + 1, steps)? > Level::Action {
                            return Err(TemporalError::Unsupported(
                                "SelectSeq callback context/level".into(),
                            ));
                        }
                        todo.push((body, captured, depth + 1));
                    }
                    todo.push((sequence, scope.clone(), depth + 1));
                    continue;
                }
                if standard == Some(StdOp::FunctionsFoldFunctionOnSet)
                    && let [
                        Arg::Op { op: function, .. },
                        Arg::Expr { .. },
                        Arg::Expr { .. },
                        Arg::Expr { .. },
                    ] = args
                {
                    let mut work = 100_000_usize.saturating_sub(*steps);
                    let native = ev
                        .scope_native_operator_analysis(&scope, function, &mut work)
                        .map_err(TemporalError::from)?;
                    *steps = 100_000 - work;
                    if matches!(native, Some(StdOp::IntegersPlus | StdOp::NaturalsPlus)) {
                        self.operator_context(function, &scope, depth + 1, steps)?;
                        todo.extend(
                            meta.expr
                                .children()
                                .into_iter()
                                .map(|child| (child, scope.clone(), depth + 1)),
                        );
                        continue;
                    }
                }
                if args.iter().any(|a| matches!(a, Arg::Op { .. })) {
                    return Err(TemporalError::Unsupported(
                        "higher-order periodic predicate argument".into(),
                    ));
                }
            }
            todo.extend(
                meta.expr
                    .children()
                    .into_iter()
                    .map(|c| (c, scope.clone(), depth + 1)),
            );
        }
        Ok(())
    }
}
