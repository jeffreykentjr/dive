//! Pure bound-predicate lowering to the formula language kernel.
//!
//! Expands WF/SF through enabledness and non-stuttering occurrences, following
//! TLC's observable source-conversion errors. Refusals name the
//! source expression; callers must not remove a model's liveness refusal merely
//! because an individual predicate lowers successfully.

use dive_eval::{
    ConstBinding, ErrorClass, EvalError, Scope, SlotView, St, StateRef, SubstitutedCall,
    takes_values,
};
use dive_ir::{
    Arg, ConstId, DefId, DefScope, Effects, Expr, ExprId, JunctionKind, Level, OpRef, Origin,
    QuantKind, StdOp,
};
use dive_model::{Model, Pred};
use dive_value::Value;

use crate::formula::{Atom, AtomKind, Formula, FormulaError, Limits, Node};

/// The semantics of a bound atom in the temporal language.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomTest {
    /// Evaluate the original predicate as a boolean.
    Predicate,
    /// Existential successor existence, optionally requiring subscript change.
    Enabled {
        /// State-level subscript for `<<A>>_v`, if requested.
        sub: Option<ExprId>,
    },
    /// TLC retains directly syntactic `~ENABLED A` as one state atom.
    NegatedEnabled {
        /// Pure action in the original predicate scope.
        action: ExprId,
    },
    /// The action holds and the state-level subscript changes on this edge.
    Nonstuttering {
        /// State-level subscript.
        sub: ExprId,
    },
}

/// A pure state or action predicate retained in its bound scope.
#[derive(Clone, Debug)]
pub struct PredicateAtom {
    /// The expression and the operator/instance context in which to evaluate it.
    pub pred: Pred,
    /// The predicate's evaluation domain.
    pub kind: AtomKind,
    /// Predicate, enabledness or non-stuttering action semantics.
    pub test: AtomTest,
}

pub(crate) enum AtomError {
    Core(EvalError),
    NonBoolean(EvalError),
}
/// The expression actuals of a call.
fn actuals(args: &[Arg]) -> impl Iterator<Item = ExprId> + '_ {
    args.iter().filter_map(|arg| match arg {
        Arg::Expr { expr, .. } => Some(*expr),
        Arg::Op { .. } => None,
    })
}

impl AtomError {
    pub(crate) fn class(&self) -> ErrorClass {
        match self {
            Self::Core(error) | Self::NonBoolean(error) => error.class(),
        }
    }

    pub(crate) fn error(&self) -> &EvalError {
        match self {
            Self::Core(error) | Self::NonBoolean(error) => error,
        }
    }

    pub(crate) fn into_error(self) -> EvalError {
        match self {
            Self::Core(error) | Self::NonBoolean(error) => error,
        }
    }
}
impl From<EvalError> for AtomError {
    fn from(error: EvalError) -> Self {
        Self::Core(error)
    }
}

impl PredicateAtom {
    /// Evaluates an atom in the model's retained scope. ENABLED uses TLC's
    /// checker-side search, independently of the retained behavior graph.
    ///
    /// # Errors
    /// Missing state, nonboolean predicate or a core evaluation error.
    pub fn evaluate(&self, model: &Model, st: &St) -> Result<bool, EvalError> {
        self.evaluate_detailed(model, st)
            .map_err(AtomError::into_error)
    }

    pub(crate) fn evaluate_detailed(&self, model: &Model, st: &St) -> Result<bool, AtomError> {
        let ev = &model.evaluator;
        let scope = &self.pred.scope;
        ev.validate_model_context(&model.ir, &model.names)
            .map_err(EvalError::from)?;
        ev.validate_predicate(scope, self.pred.expr)?;
        match self.test {
            AtomTest::Enabled { sub } => {
                return Ok(ev.enabled_scoped(scope, self.pred.expr, sub, current(st)?)?);
            }
            AtomTest::NegatedEnabled { action } => {
                ev.validate_predicate(scope, action)?;
                return Ok(!ev.enabled_scoped(scope, action, None, current(st)?)?);
            }
            AtomTest::Nonstuttering { sub } => {
                ev.validate_predicate(scope, sub)?;
                let (StateRef::Vals(before), StateRef::Vals(after)) = (&st.s0, &st.s1) else {
                    return Err(
                        EvalError::general("non-stuttering atom requires two states").into(),
                    );
                };
                let a = ev.eval_scoped(scope, sub, &St::state(before.clone()))?;
                let b = ev.eval_scoped(scope, sub, &St::state(after.clone()))?;
                if ev.same_state_values(&a, &b)? {
                    return Ok(false);
                }
            }
            AtomTest::Predicate => {}
        }
        let value = match ev.eval_scoped(scope, self.pred.expr, st) {
            // `[A]_v` holds on a step that changes nothing, whatever `A` is.
            // TLC checks such a property on generated steps only, so it never
            // evaluates `A` on the stutter this graph closes a state with.
            Err(error)
                if error.class() == ErrorClass::Eval
                    && self.checked_step(model)
                    && unchanged(st) =>
            {
                return Ok(true);
            }
            value => value?,
        };
        match value {
            Value::Bool(b) => Ok(b),
            v => Err(AtomError::NonBoolean(EvalError::general(format!(
                "temporal predicate is {}, not boolean",
                v.kind_name()
            )))),
        }
    }

    /// Whether this is a step formula `[A]_v` of a property `[][A]_v`, which
    /// the search checks on every generated step.
    fn checked_step(&self, model: &Model) -> bool {
        self.kind == AtomKind::Action
            && model
                .implied_actions
                .iter()
                .any(|step| step.pred.expr == self.pred.expr)
            && matches!(model.ir.expr(self.pred.expr), Expr::StepBox { .. })
    }
}

/// Whether the step of `st` leaves every variable as it is.
fn unchanged(st: &St) -> bool {
    matches!((&st.s0, &st.s1), (StateRef::Vals(before), StateRef::Vals(after)) if before == after)
}

/// The current state an `ENABLED` atom is decided in.
fn current(st: &St) -> Result<dive_eval::next::StateVals, EvalError> {
    match &st.s0 {
        StateRef::Vals(state) => Ok(state.clone()),
        _ => Err(EvalError::general("ENABLED atom requires a current state")),
    }
}

/// A formula over bound predicates. Atom indices refer to `atoms`.
#[derive(Clone, Debug)]
pub struct Plan {
    /// The checked boolean/always/eventually formula.
    pub formula: Formula,
    /// Pure predicates in deterministic encounter order. No atom is evaluated
    /// while lowering, except constant-level boolean expressions.
    pub atoms: Vec<PredicateAtom>,
    /// What each atom is where it has no value, or empty: an error.
    pub(crate) missing: Vec<Missing>,
}

/// A source expression with its retained span and display location.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    /// The source expression.
    pub expr: ExprId,
    /// Its source span.
    pub origin: Origin,
    /// Human-readable module and line/column location.
    pub location: String,
}

impl Source {
    pub(crate) fn new(model: &Model, expr: ExprId) -> Self {
        // The source position also of a numeral, which the evaluator's
        // location names by its value, as TLC does.
        let (origin, location) = model.ir.nodes().get(expr.index()).map_or_else(
            || {
                (
                    Origin::NONE,
                    format!("unchecked expression reference {}", expr.index()),
                )
            },
            |node| (node.origin, model.ir.location(&node.origin)),
        );
        Self {
            expr,
            origin,
            location,
        }
    }
}

/// A named planning refusal with both call-site and operand context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    /// The root predicate the caller requested.
    pub request: Source,
    /// The source operand at which planning stopped.
    pub cause: Source,
    /// The feature or evaluation diagnostic.
    pub detail: String,
}

/// A refusal or explicit planning bound. No variant is a model-checking verdict.
/// Diagnostic data is boxed so successful planning results remain small.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanningError {
    /// A named feature or evaluation that cannot be planned exactly yet.
    Unsupported(Box<Refusal>),
    /// An actual constant evaluation failure during TLC source conversion.
    /// The original typed error is retained; this is never a model verdict.
    Evaluation {
        /// TLC error class, code, text and expression origin.
        error: EvalError,
        /// Source operand evaluated during conversion.
        source: Box<Source>,
    },
    /// Formula construction or resource limit.
    Formula {
        /// The construction failure.
        error: FormulaError,
        /// The root predicate whose planning failed.
        source: Box<Source>,
    },
}

impl PlanningError {
    /// A stable diagnostic code: unsupported planning, resource limit or
    /// an internal formula-reference inconsistency.
    #[must_use]
    pub fn code(&self) -> &'static str {
        match self {
            Self::Unsupported(_) => "DIVE-L0020",
            Self::Evaluation { .. } => "DIVE-L0023",
            Self::Formula {
                error: FormulaError::Limit(_),
                ..
            } => "DIVE-L0021",
            Self::Formula {
                error: FormulaError::Reference(_),
                ..
            } => "DIVE-L0022",
        }
    }
    fn formula(model: &Model, expr: ExprId, error: FormulaError) -> Self {
        Self::Formula {
            error,
            source: Box::new(Source::new(model, expr)),
        }
    }
}
impl std::fmt::Display for PlanningError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported(r) => write!(
                f,
                "{}: unsupported liveness planning in {}: {} (at {})",
                self.code(),
                r.request.location,
                r.detail,
                r.cause.location
            ),
            Self::Evaluation { error, source } => {
                write!(f, "{} at {}: {error}", self.code(), source.location)
            }
            Self::Formula { error, source } => {
                write!(f, "{} at {}: {error}", self.code(), source.location)
            }
        }
    }
}
impl std::error::Error for PlanningError {}

mod blocker;
mod memo;
mod missing;
pub(crate) use missing::Missing;

struct Lower<'a> {
    memo: memo::Memo<'a>,
    model: &'a Model,
    limits: Limits,
    nodes: Vec<Node>,
    atoms: Vec<PredicateAtom>,
    steps: usize,
    root_expr: ExprId,
    root_scope: Option<Scope>,
    /// The first temporal-level `<=>` met, in conversion order. TLC's
    /// `astToLive` has no case for it (error 2213); dive expands it.
    equivalence: Option<ExprId>,
    /// Set while [`contains_action`] asks for the level a formula has, not the one
    /// to evaluate it at: whether a recursive leaf's level was not decided.
    undecided: Option<bool>,
    /// Whether the formula is reached through an argument, with no temporal
    /// operator in between. TLC keeps such an action whole
    /// ([`Lower::written_step`]).
    argument: bool,
}

/// The atoms of one actual, fully bound behavior prefix, lowered once and
/// literally cloned into every original configured property plan of a batch.
/// This private token is meaningful only in that batch's analysis invocation.
#[derive(Clone, Copy)]
pub(crate) struct FrozenPrefix {
    owner: u64,
    atoms: usize,
}

/// A member of a planner-issued frozen prefix, never an expression/scope key.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct FrozenAtom {
    owner: u64,
    index: usize,
    action: bool,
}

// Tokens are never reused, even across separately prepared batches with the
// same expressions/scopes. Exhaustion merely declines optional reuse.
static NEXT_FROZEN_PREFIX: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

impl FrozenPrefix {
    /// The token of prefix atom `index` of kind `kind`; property-owned atoms
    /// (at or after the prefix length) receive none.
    pub(crate) fn atom(self, index: usize, kind: AtomKind) -> Option<FrozenAtom> {
        (index < self.atoms).then_some(FrozenAtom {
            owner: self.owner,
            index,
            action: kind == AtomKind::Action,
        })
    }
}

impl FrozenAtom {
    pub(crate) const fn action(self) -> bool {
        self.action
    }
    pub(crate) const fn owner(self) -> u64 {
        self.owner
    }
    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

/// Whether planning refuses the native operator `op` in a temporal formula's
/// operator argument.
fn unforwarded(op: StdOp) -> bool {
    op.impure()
        || op.creates_runtime_names()
        || matches!(
            op.support(),
            dive_ir::StdSupport::Io | dive_ir::StdSupport::Introspection
        )
}

impl Lower<'_> {
    fn refused(&self, expr: ExprId, detail: impl Into<String>) -> PlanningError {
        PlanningError::Unsupported(Box::new(Refusal {
            request: Source::new(self.model, self.root_expr),
            cause: Source::new(self.model, expr),
            detail: detail.into(),
        }))
    }

    /// [`Self::refused`] naming the operator or construct in the source that
    /// planning cannot admit; `detail` when the source alone does not show it.
    fn refused_use(&self, expr: ExprId, detail: &str) -> PlanningError {
        self.refused_use_in(expr, false, detail)
    }

    /// [`Self::refused_use`] for a use inside an `INSTANCE` with
    /// substitutions when `instance` is set.
    fn refused_use_in(&self, expr: ExprId, instance: bool, detail: &str) -> PlanningError {
        match self.blocker(expr, instance) {
            Some((cause, feature)) => self.refused(cause, feature),
            None => self.refused(expr, detail),
        }
    }

    /// The refusal of a native operator reached through an operator argument.
    fn refused_native(&self, expr: ExprId, op: StdOp) -> PlanningError {
        self.refused_use(expr, &blocker::creates_string(op))
    }

    // Only an absent substitution falls back to its original declaration.
    // Explicitly unset and opaque bindings never enter this path.
    fn declaration_fallback(
        &self,
        expr: ExprId,
        scope: &Scope,
        decl: dive_ir::DeclId,
    ) -> Result<Option<Pred>, PlanningError> {
        let declaration = self.model.ir.decl(decl);
        if declaration.variable {
            return Ok(None);
        }
        let constant = declaration
            .constant
            .ok_or_else(|| self.refused(expr, "missing original substitution declaration"))?;
        self.constant_context(expr, scope, constant)
    }

    fn constant_context(
        &self,
        expr: ExprId,
        scope: &Scope,
        constant: ConstId,
    ) -> Result<Option<Pred>, PlanningError> {
        let ev = &self.model.evaluator;
        match ev.constant_binding(constant) {
            Some(ConstBinding::Value(_)) => Ok(None),
            Some(ConstBinding::Def(def)) => {
                let def = self.checked_definition(expr, def)?;
                let target = self.model.ir.def(def);
                if target.level != Level::Constant
                    || ev.is_recursive(def)
                    || !target.params.is_empty()
                {
                    return Err(self.refused(
                        expr,
                        "nonconstant/recursive/parameterized constant override",
                    ));
                }
                let scope = ev
                    .scope_enter(scope, def)
                    .map_err(|error| self.refused_evaluation(expr, error, ""))?;
                Ok(Some(Pred::new(target.body, scope)))
            }
            None => Err(self.refused(expr, "unbound predicate constant")),
        }
    }

    fn checked_definition(&self, expr: ExprId, def: DefId) -> Result<DefId, PlanningError> {
        if self.model.ir.defs().get(def.index()).is_none() {
            return Err(self.refused(expr, "missing scoped definition"));
        }
        let target = self.model.evaluator.redirected(def);
        if self.model.ir.defs().get(target.index()).is_none() {
            return Err(self.refused(expr, "missing redirected scoped definition"));
        }
        Ok(target)
    }

    fn push(&mut self, n: Node) -> Result<usize, PlanningError> {
        if self.nodes.len() >= self.limits.formula_nodes {
            return Err(PlanningError::formula(
                self.model,
                self.root_expr,
                FormulaError::Limit("lowered formula nodes"),
            ));
        }
        let i = self.nodes.len();
        self.nodes.push(n);
        Ok(i)
    }

    fn step(&mut self) -> Result<(), PlanningError> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.limits.expansion_steps {
            return Err(PlanningError::formula(
                self.model,
                self.root_expr,
                FormulaError::Limit("predicate lowering steps"),
            ));
        }
        Ok(())
    }

    fn bool_constant(&self, expr: ExprId, scope: &Scope) -> Result<bool, PlanningError> {
        match self
            .model
            .evaluator
            .eval_scoped(scope, expr, &St::constant())
        {
            Ok(Value::Bool(b)) => Ok(b),
            Ok(_) if matches!(&self.model.ir.nodes()[expr.index()].expr, Expr::Num(_)) => {
                let Expr::Num(text) = &self.model.ir.nodes()[expr.index()].expr else {
                    return Err(self.refused(expr, "constant expression shape changed"));
                };
                Err(PlanningError::Evaluation {
                    error: EvalError::not_boolean(text).at(expr),
                    source: Box::new(Source::new(self.model, expr)),
                })
            }
            Ok(v) => Err(self.refused(
                expr,
                format!(
                    "constant temporal operand is {}, not boolean",
                    v.kind_name()
                ),
            )),
            Err(error) if matches!(error.class(), ErrorClass::Eval | ErrorClass::Interrupted) => {
                Err(PlanningError::Evaluation {
                    error,
                    source: Box::new(Source::new(self.model, expr)),
                })
            }
            Err(e) => Err(self.refused(expr, format!("constant temporal operand: {e}"))),
        }
    }

    fn refused_evaluation(&self, expr: ExprId, error: EvalError, context: &str) -> PlanningError {
        let expr = error
            .origin()
            .filter(|origin| self.model.ir.nodes().get(origin.index()).is_some())
            .unwrap_or(expr);
        if error.class() == ErrorClass::Interrupted {
            PlanningError::Evaluation {
                error,
                source: Box::new(Source::new(self.model, expr)),
            }
        } else if let Some((cause, feature)) = self.unsupported_use(expr, &error) {
            self.refused(cause, feature)
        } else {
            self.refused(expr, format!("{context}{error}"))
        }
    }

    /// Whether a call of `def` in `scope` is a recursive leaf, on a state or
    /// a step ([`dive_eval::Evaluator::recursive_action_leaf`]), outside any
    /// INSTANCE substitution, so that its arguments alone carry the caller's
    /// context.
    fn recursive_leaf(&self, scope: &Scope, def: DefId) -> bool {
        !scope.has_substitutions() && self.model.evaluator.recursive_action_leaf(def)
    }

    /// The level to evaluate a call of a recursive leaf at, apart from its
    /// expression arguments. Only a proof that it is a state predicate makes
    /// it less than an action.
    fn leaf_level(&mut self, def: DefId, args: &[Arg]) -> Level {
        let ev = &self.model.evaluator;
        let level = if self.undecided.is_some() {
            ev.recursive_call_level(def, args)
        } else {
            ev.recursive_leaf_level(def)
        };
        if level.is_none() {
            self.undecided = self.undecided.map(|_| true);
        }
        level.unwrap_or(Level::Action)
    }

    /// The level of `expr` in `scope`, where a call in it that cannot be
    /// expanded is evaluated whole ([`dive_eval::Evaluator::scope_whole`]).
    fn whole(&mut self, expr: ExprId, scope: &Scope) -> Option<Level> {
        // What it reaches depends on the operators the scope holds.
        self.memo.demands += 1;
        let whole = self.model.evaluator.scope_whole(scope, expr)?;
        if !whole.decided && self.undecided.is_some() {
            self.undecided = Some(true);
        }
        Some(whole.level)
    }

    /// [`Self::whole`] for a call the purity walk meets, which `ENABLED` may
    /// contain: there an action that a name stands for has no value.
    fn whole_operand(&mut self, expr: ExprId, scope: &Scope, inside_query: bool) -> bool {
        self.memo.demands += 1;
        self.model
            .evaluator
            .scope_whole(scope, expr)
            .is_some_and(|whole| !inside_query || whole.captured <= Level::State)
    }

    /// Whether a call of `def`, not a [`Self::recursive_leaf`], cannot be
    /// expanded because it is recursive.
    fn unexpanded(&self, def: DefId) -> bool {
        let ev = &self.model.evaluator;
        self.model.ir.def(def).std.is_none() && !ev.is_value_override(def) && ev.is_recursive(def)
    }

    /// Checks an operator that a call passes: whole, or by expanding it.
    fn operator_argument(
        &mut self,
        expr: ExprId,
        operator: &OpRef,
        scope: &Scope,
        depth: usize,
    ) -> Result<(), PlanningError> {
        let ev = &self.model.evaluator;
        if ev.scope_whole_operator(scope, operator).is_some() {
            return self.step();
        }
        self.operator_context(expr, operator, scope, depth)
    }

    /// Checks an argument of a call that applies an operator parameter: whole,
    /// or by expanding it.
    fn forwarded_argument(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<(), PlanningError> {
        if self.model.evaluator.scope_whole(scope, expr).is_some() {
            return self.step();
        }
        self.forwarded_context(expr, scope, depth)
    }

    // Constants remain value-bound. Pure state/action arguments stay lazy so priming
    // inside the callee still reads the caller's successor, not a frozen value.
    fn scoped_call(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        def: DefId,
        args: &[Arg],
        depth: usize,
    ) -> Result<Scope, PlanningError> {
        self.step()?;
        if depth > 256 || args.len() > self.limits.formula_nodes {
            return Err(PlanningError::formula(
                self.model,
                self.root_expr,
                FormulaError::Limit("scoped call bindings/depth"),
            ));
        }
        let ev = &self.model.evaluator;
        let def = self.checked_definition(expr, def)?;
        let d = self.model.ir.def(def);
        if ev.is_recursive(def) || d.std.is_some() || ev.is_value_override(def) {
            return Err(self.refused_use_in(
                expr,
                scope.has_substitutions(),
                "recursive/overridden/higher-order temporal call",
            ));
        }
        let mut constant = true;
        for arg in args {
            let Arg::Expr { expr: arg, .. } = arg else {
                if let Arg::Op { op, .. } = arg {
                    self.operator_argument(expr, op, scope, depth + 1)?;
                }
                constant = false;
                continue;
            };
            let level = self.scoped_level(*arg, scope, depth + 1)?;
            // A pure value/action helper may read an action argument in
            // the actual edge, and so may a temporal one that applies
            // fairness or `[_]_v` to it.
            if level == Level::Temporal {
                self.memo.demands += 1;
                if scope.has_substitutions() {
                    return Err(self.refused(*arg, "temporal argument inside INSTANCE context"));
                }
                self.forwarded_context_mode(*arg, scope, depth + 1, true)?;
            } else {
                self.pure_scoped(*arg, scope, depth + 1)?;
            }
            constant &= level == Level::Constant && !ev.scope_keeps_argument(scope, *arg);
        }
        if constant {
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                let Arg::Expr { expr: arg, .. } = arg else {
                    return Err(self.refused(expr, "operator argument in temporal call"));
                };
                self.memo.eager(ev, scope, *arg);
                match ev.eval_scoped(scope, *arg, &St::constant()) {
                    Ok(value) => values.push(value),
                    // A constant argument over a static-analysis binder has
                    // no value; analysis keeps it lazy, as for state level.
                    Err(e) if e.is_analysis_only() => {
                        return ev
                            .scope_apply(scope, def, args)
                            .map_err(|e| self.refused_evaluation(expr, e, ""));
                    }
                    Err(e) => {
                        return Err(self.refused_evaluation(
                            *arg,
                            e,
                            "constant temporal argument: ",
                        ));
                    }
                }
            }
            ev.scope_call_values(scope, def, values)
                .map_err(|e| self.refused_evaluation(expr, e, ""))
        } else {
            ev.scope_apply(scope, def, args)
                .map_err(|e| self.refused_evaluation(expr, e, ""))
        }
    }

    // A direct declaration retains its configured origin. Do not route it
    // through captured-operator analysis, where that origin is intentionally
    // unavailable. This projects lazy bindings only; callers inspect the body.
    fn configured_call(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        constant: ConstId,
        args: &[Arg],
        depth: usize,
    ) -> Result<(DefId, Scope), PlanningError> {
        self.step()?;
        if depth > 256 || args.len() > self.limits.formula_nodes {
            return Err(PlanningError::formula(
                self.model,
                self.root_expr,
                FormulaError::Limit("configured call bindings/depth"),
            ));
        }
        let ev = &self.model.evaluator;
        ev.validate_model_context(&self.model.ir, &self.model.names)
            .map_err(|e| self.refused(expr, e.to_string()))?;
        ev.validate_predicate(scope, expr)
            .map_err(|e| self.refused_evaluation(expr, e, ""))?;
        let Some(ConstBinding::Def(def)) = ev.constant_binding(constant) else {
            return Err(self.refused(expr, "unbound/value-bound predicate operator"));
        };
        let def = self.checked_definition(expr, def)?;
        let target = self.model.ir.def(def);
        if self
            .model
            .ir
            .node(target.body)
            .effects
            .contains(Effects::USES_ENABLED)
        {
            return Err(self.refused(expr, "configured ENABLED target"));
        }
        if target.scope != DefScope::TopLevel
            || target.recursive
            || target.std.is_some()
            || ev.is_value_override(def)
            || target.level > Level::Action
            || target.params.iter().any(|p| p.arity != 0)
        {
            return Err(self.refused_use(expr, "configured predicate operator target"));
        }
        let called = ev
            .scope_apply(scope, def, args)
            .map_err(|e| self.refused_evaluation(expr, e, ""))?;
        for arg in args {
            let Arg::Expr { expr: actual, .. } = arg else {
                return Err(self.refused(expr, "higher-order configured predicate argument"));
            };
            // Inspect unused actuals too, without forcing a value or binder
            // domain. Runtime preflight follows the actually used lazy slots.
            self.pure_scoped_mode(*actual, scope, depth + 1, true, false)?;
        }
        // Configured origin must survive the body's ordinary helper/lazy bindings.
        // This inspection never evaluates a binder domain or consults a checked atom.
        self.pure_scoped_mode(target.body, &called, depth + 1, true, false)?;
        Ok((def, called))
    }

    /// What a call of an operator an instance substitutes applies.
    fn substituted_call(
        &self,
        expr: ExprId,
        scope: &Scope,
        decl: dive_ir::DeclId,
        args: &[Arg],
    ) -> Result<SubstitutedCall, PlanningError> {
        self.model
            .evaluator
            .scope_substituted_call(scope, decl, args)
            .map_err(|e| self.refused_evaluation(expr, e, ""))
    }

    fn operator_context(
        &mut self,
        expr: ExprId,
        operator: &OpRef,
        scope: &Scope,
        depth: usize,
    ) -> Result<(), PlanningError> {
        self.step()?;
        let mut remaining = self.limits.expansion_steps.saturating_sub(self.steps);
        let native =
            self.model
                .evaluator
                .scope_native_operator_analysis(scope, operator, &mut remaining);
        self.steps = self.limits.expansion_steps - remaining;
        let (def, analysis) = if native
            .map_err(|e| self.refused_evaluation(expr, e, ""))?
            .is_some()
        {
            (None, scope.clone())
        } else {
            let (def, analysis) = self
                .model
                .evaluator
                .scope_operator_analysis(scope, operator)
                .map_err(|e| self.refused_evaluation(expr, e, ""))?
                .ok_or_else(|| {
                    self.refused_use(expr, "opaque/recursive/higher-order operator capture")
                })?;
            (Some(def), analysis)
        };
        let mut remaining = self.limits.expansion_steps.saturating_sub(self.steps);
        let captures = self
            .model
            .evaluator
            .scope_operator_captures(&analysis, &mut remaining);
        self.steps = self.limits.expansion_steps - remaining;
        let captures = captures
            .map_err(|e| self.refused_evaluation(expr, e, ""))?
            .ok_or_else(|| self.refused_use(expr, "opaque captured operator context"))?;
        for (body, captured) in captures {
            self.forwarded_context(body, &captured, depth + 1)?;
        }
        if let Some(def) = def {
            self.forwarded_context(self.model.ir.def(def).body, &analysis, depth + 1)?;
        }
        Ok(())
    }

    // Native actuals retain their original runtime call and scope; they do
    // not acquire a synthetic user body or a temporal/action argument.
    fn native_parameter(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        local: dive_ir::LocalRef,
        args: &[Arg],
        depth: usize,
    ) -> Result<Option<Level>, PlanningError> {
        let mut remaining = self.limits.expansion_steps.saturating_sub(self.steps);
        let native = self.model.evaluator.scope_native_operator_analysis(
            scope,
            &OpRef::Param(local),
            &mut remaining,
        );
        self.steps = self.limits.expansion_steps - remaining;
        let Some(native) = native.map_err(|e| self.refused_evaluation(expr, e, ""))? else {
            return Ok(None);
        };
        if i32::try_from(args.len()).ok() != Some(native.java_arity()) {
            return Err(self.refused(expr, "native operator argument arity"));
        }
        self.operator_context(expr, &OpRef::Param(local), scope, depth + 1)?;
        let mut level = Level::Constant;
        for arg in args {
            let Arg::Expr { expr: body, .. } = arg else {
                return Err(self.refused(expr, "native higher-order argument"));
            };
            self.forwarded_context(*body, scope, depth + 1)?;
            let actual = self.scoped_level(*body, scope, depth + 1)?;
            if actual > Level::State {
                return Err(self.refused(*body, "native action/temporal argument"));
            }
            level = level.max(actual);
        }
        Ok(Some(level))
    }

    /// The body that applying the operator parameter `local` runs, or `None`
    /// for an operator that is not expanded: the call is evaluated whole.
    fn parameter_call(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        local: dive_ir::LocalRef,
        args: &[Arg],
        depth: usize,
    ) -> Result<Option<(DefId, Scope)>, PlanningError> {
        let operator = OpRef::Param(local);
        let expanded = self
            .model
            .evaluator
            .scope_operator_analysis(scope, &operator)
            .map_err(|e| self.refused_evaluation(expr, e, ""))?;
        if expanded.is_none() && self.whole(expr, scope).is_some() {
            return Ok(None);
        }
        self.operator_argument(expr, &operator, scope, depth + 1)?;
        for arg in args {
            let Arg::Expr { expr: body, .. } = arg else {
                return Err(self.refused(expr, "higher-order operator actual"));
            };
            self.forwarded_argument(*body, scope, depth + 1)?;
        }
        self.model
            .evaluator
            .scope_apply_param(scope, local, args)
            .ok_or_else(|| self.refused(expr, "opaque operator parameter"))?
            .map(Some)
            .map_err(|e| self.refused_evaluation(expr, e, ""))
    }

    fn forwarded_context(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<(), PlanningError> {
        self.forwarded_context_mode(expr, scope, depth, false)
    }

    // Only a first-order temporal expression actual retains direct queries for
    // ordinary formula lowering. Operator captures and native/provider actuals
    // stay query-free; leaf admission still applies the scoped query/data guards.
    // Admission proof for a temporal expression argument. Keep its lexical
    // scope; do not force it as a constant or trust a formal's static level.
    // This walk does not interpret temporal truth or materialize binders.
    #[allow(
        clippy::too_many_lines,
        reason = "explicit retained temporal context admission and refusal paths"
    )]
    fn forwarded_context_mode(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        temporal_actual: bool,
    ) -> Result<(), PlanningError> {
        let mut todo = vec![(expr, scope.clone(), depth)];
        while let Some((e, sc, depth)) = todo.pop() {
            self.step()?;
            if depth > 256 {
                return Err(PlanningError::formula(
                    self.model,
                    self.root_expr,
                    FormulaError::Limit("forwarded temporal context depth"),
                ));
            }
            let ir = &self.model.ir;
            let ev = &self.model.evaluator;
            let n = ir.nodes().get(e.index()).ok_or_else(|| {
                self.refused(self.root_expr, "missing forwarded temporal expression")
            })?;
            if n.effects.intersects(Effects::LIVE_TLCGET)
                || ev.impure_after_startup_in(e, &sc)
                || ev.scope_shares_side_effects(&sc)
            {
                return Err(self.refused_use(e, "effectful forwarded temporal context"));
            }
            if !temporal_actual && n.effects.contains(Effects::USES_ENABLED) {
                return Err(self.refused(e, "ENABLED in forwarded operator capture"));
            }
            match &n.expr {
                Expr::Unbound(_) | Expr::Unevaluable(_) => {
                    return Err(self.refused(e, "unbound/unevaluable operator capture"));
                }
                Expr::Local(r) => match ev.scope_slot(&sc, *r) {
                    SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant => {
                        continue;
                    }
                    SlotView::Lazy(body, inner) => {
                        todo.push((body, inner, depth + 1));
                        continue;
                    }
                    _ => return Err(self.refused(e, "opaque forwarded temporal local")),
                },
                Expr::SubstRef { decl, primed } => match ev
                    .scope_substitution(&sc, *decl, &St::constant(), *primed)
                    .map_err(|error| self.refused_evaluation(e, error, ""))?
                {
                    Some(
                        SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant,
                    ) => continue,
                    Some(SlotView::Lazy(body, inner)) => {
                        todo.push((body, inner, depth + 1));
                        continue;
                    }
                    None => {
                        if let Some(pred) = self.declaration_fallback(e, &sc, *decl)? {
                            todo.push((pred.expr, pred.scope, depth + 1));
                        }
                        continue;
                    }
                    _ => return Err(self.refused(e, "opaque forwarded temporal substitution")),
                },
                Expr::Let { body, .. } => {
                    todo.push((
                        *body,
                        ev.scope_let(&sc, e)
                            .map_err(|err| self.refused_evaluation(e, err, ""))?,
                        depth + 1,
                    ));
                    continue;
                }
                Expr::Subst { body, .. } => {
                    todo.push((
                        *body,
                        ev.scope_subst(&sc, e)
                            .map_err(|err| self.refused_evaluation(e, err, ""))?,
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
                        .map_err(|err| self.refused_evaluation(e, err, ""))?;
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
                        self.operator_argument(e, op, &sc, depth + 1)?;
                    }
                }
                let op = match op {
                    OpRef::Subst(decl) => match self.substituted_call(e, &sc, decl, args)? {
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
                            .native_parameter(e, &sc, local, args, depth + 1)?
                            .is_some()
                        {
                            continue;
                        }
                        if let Some((def, called)) =
                            self.parameter_call(e, &sc, local, args, depth + 1)?
                        {
                            todo.push((ir.def(def).body, called, depth + 1));
                        }
                        continue;
                    }
                    OpRef::Def(d) => {
                        let d = self.checked_definition(e, d)?;
                        let def = ir.def(d);
                        if self.unexpanded(d) && self.whole(e, &sc).is_some() {
                            continue;
                        }
                        if ev.is_recursive(d) || ev.is_value_override(d) {
                            return Err(
                                self.refused_use(e, "recursive/overridden forwarded temporal call")
                            );
                        }
                        if def.std.is_none() {
                            todo.push((
                                def.body,
                                ev.scope_apply(&sc, d, args)
                                    .map_err(|err| self.refused_evaluation(e, err, ""))?,
                                depth + 1,
                            ));
                            continue;
                        }
                        if let Some(op) = def.std.filter(|op| unforwarded(*op)) {
                            return Err(self.refused_native(e, op));
                        }
                        if def.std == Some(StdOp::TlcTLCGet) {
                            return Err(
                                self.refused_use(e, "checker introspection in temporal argument")
                            );
                        }
                    }
                    OpRef::Std(op) if unforwarded(op) => {
                        return Err(self.refused_native(e, op));
                    }
                    OpRef::Std(StdOp::TlcTLCGet) | OpRef::Const(_) | OpRef::Subst(_) => {
                        return Err(
                            self.refused_use(e, "opaque/checker forwarded temporal operator")
                        );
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

    // SANY's levels on a formal parameter assume a constant. Follow its actual
    // context before deciding whether an atom is constant, state or action.
    fn scoped_level(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<Level, PlanningError> {
        self.scoped_level_mode(expr, scope, depth, false)
    }

    fn scoped_level_mode(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        query_state: bool,
    ) -> Result<Level, PlanningError> {
        self.step()?;
        let key = self
            .memo
            .key(&self.model.evaluator, scope, expr, query_state);
        if let Some(&(level, proved)) = key.as_ref().and_then(|k| self.memo.levels.get(k))
            && depth <= proved
        {
            return Ok(level);
        }
        let before = self.memo.demands;
        let level = self.scoped_level_walk(expr, scope, depth, query_state)?;
        self.memo.record_level(key, before, level, depth);
        Ok(level)
    }
    #[allow(
        clippy::too_many_lines,
        reason = "scoped actual levels require explicit structural and ownership refusal cases"
    )]
    fn scoped_level_walk(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        query_state: bool,
    ) -> Result<Level, PlanningError> {
        if depth > 256 {
            return Err(PlanningError::formula(
                self.model,
                self.root_expr,
                FormulaError::Limit("scoped level depth"),
            ));
        }
        let ir = &self.model.ir;
        let ev = &self.model.evaluator;
        let node = ir
            .nodes()
            .get(expr.index())
            .ok_or_else(|| self.refused(expr, "missing scoped expression"))?;
        // Routing only: the query operand is an inner successor namespace.
        // Existing level callers keep their original conservative traversal.
        if query_state && matches!(node.expr, Expr::Enabled(_)) {
            return Ok(Level::State);
        }
        match &node.expr {
            Expr::Prime(body) => {
                return Ok(
                    if self.scoped_level_mode(*body, scope, depth + 1, query_state)?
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
                    self.configured_call(expr, scope, *constant, args, depth + 1)?;
                return self.scoped_level_mode(ir.def(def).body, &called, depth + 1, query_state);
            }
            Expr::Apply {
                callee: OpRef::Subst(decl),
                args,
            } => {
                let (def, called) = match self.substituted_call(expr, scope, *decl, args)? {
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
                                query_state,
                            )?);
                        }
                        return Ok(level);
                    }
                    SubstitutedCall::Constant(constant) => {
                        self.configured_call(expr, scope, constant, args, depth + 1)?
                    }
                    SubstitutedCall::Definition(def, called) => (def, called),
                };
                return self.scoped_level_mode(ir.def(def).body, &called, depth + 1, query_state);
            }
            Expr::Apply {
                callee: OpRef::Param(local),
                args,
            } => {
                if let Some(level) = self.native_parameter(expr, scope, *local, args, depth + 1)? {
                    return Ok(level);
                }
                let Some((def, called)) =
                    self.parameter_call(expr, scope, *local, args, depth + 1)?
                else {
                    return self
                        .whole(expr, scope)
                        .ok_or_else(|| self.refused(expr, "opaque operator parameter"));
                };
                return self.scoped_level_mode(ir.def(def).body, &called, depth + 1, query_state);
            }
            Expr::Subst { body, .. } => {
                let sc = ev
                    .scope_subst(scope, expr)
                    .map_err(|e| self.refused_evaluation(expr, e, ""))?;
                return self.scoped_level_mode(*body, &sc, depth + 1, query_state);
            }
            Expr::SubstRef { decl, primed } => {
                let level = match ev
                    .scope_substitution(scope, *decl, &St::constant(), *primed)
                    .map_err(|error| self.refused_evaluation(expr, error, ""))?
                {
                    Some(SlotView::Value(_) | SlotView::AnalysisConstant) => Level::Constant,
                    Some(SlotView::AnalysisBound) => Level::State,
                    Some(SlotView::Lazy(e, sc)) => {
                        self.scoped_level_mode(e, &sc, depth + 1, query_state)?
                    }
                    None => match self.declaration_fallback(expr, scope, *decl)? {
                        Some(pred) => {
                            self.scoped_level_mode(pred.expr, &pred.scope, depth + 1, query_state)?
                        }
                        None if ir.decl(*decl).variable => Level::State,
                        None => Level::Constant,
                    },
                    _ => return Err(self.refused(expr, "opaque substituted level")),
                };
                return Ok(if *primed && level != Level::Constant {
                    Level::Action
                } else {
                    level
                });
            }
            Expr::Let { body, .. } => {
                let sc = ev
                    .scope_let(scope, expr)
                    .map_err(|e| self.refused_evaluation(expr, e, ""))?;
                return self.scoped_level_mode(*body, &sc, depth + 1, query_state);
            }
            Expr::Local(r) => {
                return match ev.scope_slot(scope, *r) {
                    SlotView::Value(_) | SlotView::AnalysisConstant => Ok(Level::Constant),
                    SlotView::AnalysisBound => Ok(Level::State),
                    SlotView::Lazy(e, sc) => self.scoped_level_mode(e, &sc, depth + 1, query_state),
                    _ => Err(self.refused(expr, "opaque scoped level")),
                };
            }
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => {
                let leaf = self.recursive_leaf(scope, *d);
                let d = self.checked_definition(expr, *d)?;
                if leaf {
                    // Its body reaches no substitution, so its own level is
                    // static; the actuals carry the caller's context.
                    let mut level = self.leaf_level(d, args);
                    for arg in args {
                        let actual = match arg {
                            Arg::Expr { expr: actual, .. } => actual,
                            Arg::Op { op, .. } => {
                                self.operator_context(expr, op, scope, depth + 1)?;
                                continue;
                            }
                        };
                        level = level.max(self.scoped_level_mode(
                            *actual,
                            scope,
                            depth + 1,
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
                if ir.def(d).std.is_none() && !ev.is_value_override(d) && !ev.startup_fixed(d) {
                    let sc = self.scoped_call(expr, scope, d, args, depth + 1)?;
                    return self.scoped_level_mode(ir.def(d).body, &sc, depth + 1, query_state);
                }
            }
            Expr::Def(d) => {
                let leaf = self.recursive_leaf(scope, *d);
                let d = self.checked_definition(expr, *d)?;
                if leaf {
                    return Ok(self.leaf_level(d, &[]));
                }
                if ir.def(d).std.is_none() && !ev.is_value_override(d) && !ev.startup_fixed(d) {
                    let sc = self.scoped_call(expr, scope, d, &[], depth + 1)?;
                    return self.scoped_level_mode(ir.def(d).body, &sc, depth + 1, query_state);
                }
            }
            Expr::Quant { body, .. } if node.level != Level::Temporal => {
                let (scopes, domain_level) =
                    self.predicate_scopes(expr, scope, depth + 1, true, query_state)?;
                let mut level = node.level.max(domain_level);
                for sc in scopes {
                    level =
                        level.max(self.scoped_level_mode(*body, &sc, depth + 1, query_state)?);
                }
                return Ok(level);
            }
            Expr::SetMap { expr: body, .. }
            | Expr::SetFilter { pred: body, .. }
            | Expr::FcnCons { body, .. }
            | Expr::RecFcn { body, .. } => {
                let (scopes, domain_level) =
                    self.predicate_scopes(expr, scope, depth + 1, true, query_state)?;
                let mut level = node.level.max(domain_level);
                for sc in scopes {
                    level =
                        level.max(self.scoped_level_mode(*body, &sc, depth + 1, query_state)?);
                }
                return Ok(level);
            }
            _ => {}
        }
        if node.level == Level::Temporal {
            return Ok(Level::Temporal);
        }
        if let Expr::Apply { callee, args } = &node.expr {
            let mut work = self.limits.expansion_steps.saturating_sub(self.steps);
            let search = match ev.scope_collection_predicate(scope, callee, args, &mut work) {
                Ok(search) => search,
                Err(error) => {
                    return self
                        .whole(expr, scope)
                        .ok_or_else(|| self.refused_evaluation(expr, error, ""));
                }
            };
            if let Some((sequence, bodies)) = search {
                self.steps = self.limits.expansion_steps - work;
                let mut level = node.level.max(self.scoped_level_mode(
                    sequence,
                    scope,
                    depth + 1,
                    query_state,
                )?);
                for (body, captured) in bodies {
                    let callback_level =
                        self.scoped_level_mode(body, &captured, depth + 1, query_state)?;
                    if callback_level > Level::Action {
                        return Err(self.refused(expr, "SelectSeq temporal callback"));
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
            level = level.max(self.scoped_level_mode(child, scope, depth + 1, query_state)?);
        }
        Ok(level)
    }

    // Only static analysis uses the unknown bindings. A retained atom keeps
    // its original scope and reads bounded concrete domains at each state/edge.
    fn predicate_scopes(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        queries: bool,
        query_state: bool,
    ) -> Result<(Vec<Scope>, Level), PlanningError> {
        self.step()?;
        let bounds: &[dive_ir::Bound] = match self.model.ir.expr(expr) {
            Expr::Quant { bounds, .. }
            | Expr::SetMap { bounds, .. }
            | Expr::FcnCons { bounds, .. }
            | Expr::RecFcn { bounds, .. } => bounds,
            Expr::SetFilter { bound, .. } => std::slice::from_ref(bound),
            _ => return Err(self.refused(expr, "predicate scopes require a binder")),
        };
        let mut domain_level = Level::Constant;
        for bound in bounds {
            let dom = bound
                .domain
                .ok_or_else(|| self.refused(expr, "unbounded predicate domain"))?;
            let level = self.scoped_level_mode(dom, scope, depth + 1, query_state)?;
            // A non-recursive bounded predicate retains its original scope and evaluates
            // its domain on the concrete edge. Preserve its action level so
            // an edge-dependent domain cannot become a state predicate.
            let edge_binder = !matches!(self.model.ir.expr(expr), Expr::RecFcn { .. });
            if level > Level::State && !(edge_binder && level == Level::Action) {
                return Err(self.refused(dom, "action/temporal predicate domain"));
            }
            self.pure_scoped_mode(dom, scope, depth + 1, false, queries)?;
            domain_level = domain_level.max(level);
        }
        // A constant-domain binder is analyzed once, under constant-level
        // unknowns, not once per binding: a bound value cannot change effects
        // or any level but its own. The domain itself was checked pure above;
        // truth and concrete evaluation errors remain runtime obligations.
        if domain_level == Level::Constant
            && !matches!(self.model.ir.expr(expr), Expr::RecFcn { .. })
        {
            return self
                .model
                .evaluator
                .scope_constant_binder_analysis(scope, expr)
                .map(|sc| (vec![sc], domain_level))
                .map_err(|e| self.refused_evaluation(expr, e, ""));
        }
        if matches!(self.model.ir.expr(expr), Expr::RecFcn { .. }) {
            domain_level = domain_level.max(Level::State);
        }
        if let Expr::RecFcn { body, .. } = self.model.ir.expr(expr) {
            let analysis = self
                .model
                .evaluator
                .scope_binder_analysis(scope, expr)
                .map_err(|e| self.refused_evaluation(expr, e, ""))?;
            if self.scoped_level(*body, &analysis, depth + 1)? > Level::State {
                return Err(self.refused(expr, "action/temporal recursive function capture"));
            }
        }
        self.model
            .evaluator
            .scope_binder_analysis(scope, expr)
            .map(|sc| (vec![sc], domain_level))
            .map_err(|e| self.refused_evaluation(expr, e, ""))
    }

    fn finite_scopes(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<Vec<Scope>, PlanningError> {
        self.step()?;
        let bounds: &[dive_ir::Bound] = match self.model.ir.expr(expr) {
            Expr::Quant { bounds, .. }
            | Expr::SetMap { bounds, .. }
            | Expr::FcnCons { bounds, .. }
            | Expr::RecFcn { bounds, .. } => bounds,
            Expr::SetFilter { bound, .. } => std::slice::from_ref(bound),
            _ => return Err(self.refused(expr, "finite scopes require a finite binder")),
        };
        for bound in bounds {
            let Some(dom) = bound.domain else {
                return Err(self.refused(expr, "unbounded predicate quantifier"));
            };
            if self.scoped_level(dom, scope, depth + 1)? != Level::Constant {
                return Err(self.refused(dom, "nonconstant predicate quantifier domain"));
            }
            self.pure_scoped(dom, scope, depth + 1)?;
        }
        // Temporal binders still need concrete contexts, unlike the predicate
        // analysis above. Bound their domain storage and Cartesian contexts
        // before allocation using the remaining formula capacity. Every
        // lowered body consumes at least one node. The bounded evaluator also
        // retains its conservative guard on domain materialization; this is
        // not a claim that every rejected domain has a large final formula.
        self.model
            .evaluator
            .scope_bindings_bounded(
                scope,
                expr,
                &St::constant(),
                self.limits.formula_nodes.saturating_sub(self.nodes.len()),
            )
            .map_err(|e| {
                if e.class() == ErrorClass::ResourceLimit {
                    PlanningError::formula(
                        self.model,
                        self.root_expr,
                        FormulaError::Limit("temporal quantifier expansion storage"),
                    )
                } else {
                    self.refused_evaluation(expr, e, "temporal quantifier bindings: ")
                }
            })
    }

    fn pure_atom(&mut self, expr: ExprId, scope: &Scope) -> Result<(), PlanningError> {
        self.pure_scoped(expr, scope, 0)
    }

    fn pure_scoped(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<(), PlanningError> {
        self.pure_scoped_mode(expr, scope, depth, false, true)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "shared scoped purity walk; inspection mode never evaluates binder domains or actuals"
    )]
    fn pure_scoped_mode(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
        inspect_only: bool,
        allow_queries: bool,
    ) -> Result<(), PlanningError> {
        // The default profile decides an instance's `ENABLED` within an atom as
        // it does on its own (D-081). TLC's reading of one is not settled here.
        let instances = self.model.evaluator.options().free_primes == dive_eval::FreePrimes::Decide;
        let mut todo = vec![(expr, scope.clone(), depth, allow_queries, false)];
        let mut pending = Vec::new();
        loop {
            self.memo.finish(todo.len(), &mut pending);
            let Some((e, scope, depth, query_allowed, inside_query)) = todo.pop() else {
                break;
            };
            self.step()?;
            if !inspect_only
                && !inside_query
                && let Some(key) = self
                    .memo
                    .key(&self.model.evaluator, &scope, e, query_allowed)
                && self.memo.pure(key, depth, todo.len(), &mut pending)
            {
                continue;
            }
            if depth > 256 {
                return Err(PlanningError::formula(
                    self.model,
                    self.root_expr,
                    FormulaError::Limit("scoped predicate depth"),
                ));
            }
            let ir = &self.model.ir;
            let ev = &self.model.evaluator;
            let n = ir
                .nodes()
                .get(e.index())
                .ok_or_else(|| self.refused(e, "missing scoped expression"))?;
            if n.effects.intersects(Effects::TEMPORAL)
                || ev.impure_after_startup_in(e, &scope)
                || ev.scope_shares_side_effects(&scope)
            {
                return Err(self.refused_use(
                    e,
                    "effectful, temporal or ENABLED operand in a pure predicate atom",
                ));
            }
            // `ENABLED` is a value of its state wherever what holds it takes
            // values, and below a renamed instance where that is decided.
            let decided = takes_values(&n.expr)
                || match &n.expr {
                    Expr::StepBox { .. }
                    | Expr::StepAngle { .. }
                    | Expr::Enabled(_)
                    | Expr::Def(_)
                    | Expr::Let { .. }
                    | Expr::Local(_) => true,
                    Expr::Subst { .. } => instances,
                    _ => false,
                };
            if n.effects.contains(Effects::USES_ENABLED) && !(query_allowed && decided) {
                return Err(self.refused(e, "ENABLED outside the Boolean spine or under priming"));
            }
            match &n.expr {
                Expr::StepBox { action, sub } | Expr::StepAngle { action, sub } => {
                    todo.push((
                        *action,
                        scope.clone(),
                        depth + 1,
                        query_allowed,
                        inside_query,
                    ));
                    todo.push((*sub, scope.clone(), depth + 1, false, inside_query));
                    continue;
                }
                Expr::Enabled(action) => {
                    if !query_allowed || inspect_only || !instances && scope.has_substitutions() {
                        return Err(
                            self.refused(e, "ENABLED outside the Boolean spine or under priming")
                        );
                    }
                    todo.push((*action, scope.clone(), depth + 1, true, true));
                    continue;
                }
                Expr::Not(body) | Expr::Selected(body) | Expr::Label { body, .. } => {
                    todo.push((*body, scope.clone(), depth + 1, query_allowed, inside_query));
                    continue;
                }
                Expr::Junction { items, .. } => {
                    todo.extend(items.iter().map(|item| {
                        (*item, scope.clone(), depth + 1, query_allowed, inside_query)
                    }));
                    continue;
                }
                Expr::Let { body, .. } => {
                    let sc = ev
                        .scope_let(&scope, e)
                        .map_err(|error| self.refused_evaluation(e, error, ""))?;
                    todo.push((*body, sc, depth + 1, query_allowed, inside_query));
                    continue;
                }
                Expr::Quant { body, .. }
                | Expr::SetMap { expr: body, .. }
                | Expr::SetFilter { pred: body, .. }
                | Expr::FcnCons { body, .. } => {
                    if inspect_only {
                        let sc = ev
                            .scope_binder_analysis(&scope, e)
                            .map_err(|error| self.refused_evaluation(e, error, ""))?;
                        todo.extend(n.expr.children().into_iter().map(|child| {
                            (
                                child,
                                if child == *body {
                                    sc.clone()
                                } else {
                                    scope.clone()
                                },
                                depth + 1,
                                if child == *body { query_allowed } else { false },
                                inside_query,
                            )
                        }));
                    } else {
                        let (scopes, _) =
                            self.predicate_scopes(e, &scope, depth + 1, query_allowed, false)?;
                        todo.extend(
                            scopes
                                .into_iter()
                                .map(|sc| (*body, sc, depth + 1, query_allowed, inside_query)),
                        );
                    }
                    continue;
                }
                Expr::RecFcn { .. } if inspect_only => {
                    return Err(
                        self.refused(e, "recursive function in configured predicate argument")
                    );
                }
                Expr::RecFcn { body, .. } => {
                    let (scopes, _) = self.predicate_scopes(e, &scope, depth + 1, false, false)?;
                    todo.extend(
                        scopes
                            .into_iter()
                            .map(|sc| (*body, sc, depth + 1, false, inside_query)),
                    );
                    continue;
                }
                Expr::Local(r) => match ev.scope_slot(&scope, *r) {
                    SlotView::Function(_) if inspect_only => {
                        return Err(
                            self.refused(e, "recursive function in configured predicate context")
                        );
                    }
                    SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant => {}
                    SlotView::Lazy(body, _)
                        if inside_query && ir.node(body).level > Level::State =>
                    {
                        return Err(self.refused(e, "captured primed ENABLED source"));
                    }
                    SlotView::Lazy(body, sc) => {
                        todo.push((body, sc, depth + 1, query_allowed, inside_query));
                        continue;
                    }
                    _ => return Err(self.refused(e, "opaque scoped predicate atom")),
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
                        return Err(
                            self.refused(e, "eager substitution in configured predicate argument")
                        );
                    }
                    let sc = ev
                        .scope_subst(&scope, e)
                        .map_err(|error| self.refused_evaluation(e, error, ""))?;
                    let query_allowed = query_allowed && instances;
                    todo.push((*body, sc, depth + 1, query_allowed, inside_query));
                    continue;
                }
                Expr::SubstRef { decl, primed } => match ev
                    .scope_substitution(&scope, *decl, &St::constant(), *primed)
                    .map_err(|error| self.refused_evaluation(e, error, ""))?
                {
                    Some(
                        SlotView::Value(_) | SlotView::AnalysisBound | SlotView::AnalysisConstant,
                    ) => {}
                    Some(SlotView::Lazy(body, sc)) => {
                        todo.push((body, sc, depth + 1, false, inside_query));
                        continue;
                    }
                    None => {
                        if let Some(pred) = self.declaration_fallback(e, &scope, *decl)? {
                            todo.push((
                                pred.expr,
                                pred.scope,
                                depth + 1,
                                query_allowed,
                                inside_query,
                            ));
                        }
                    }
                    _ => return Err(self.refused(e, "opaque substituted predicate atom")),
                },
                Expr::Const(c) => {
                    if let Some(pred) = self.constant_context(e, &scope, *c)? {
                        todo.push((
                            pred.expr,
                            pred.scope,
                            depth + 1,
                            query_allowed,
                            inside_query,
                        ));
                    }
                }
                _ => {}
            }
            let call = match &n.expr {
                Expr::Def(d) => Some((OpRef::Def(*d), &[][..])),
                Expr::Apply { callee, args } => Some((callee.clone(), args.as_ref())),
                _ => None,
            };
            if let Some((op, args)) = call {
                let op = match op {
                    OpRef::Subst(decl) => match self.substituted_call(e, &scope, decl, args)? {
                        SubstitutedCall::Standard(op) => OpRef::Std(op),
                        SubstitutedCall::Builtin(op) => OpRef::Builtin(op),
                        SubstitutedCall::Constant(constant) => OpRef::Const(constant),
                        SubstitutedCall::Recursive(_) => {
                            todo.extend(
                                actuals(args).map(|arg| {
                                    (arg, scope.clone(), depth + 1, false, inside_query)
                                }),
                            );
                            continue;
                        }
                        SubstitutedCall::Definition(def, called) => {
                            todo.extend(
                                actuals(args).map(|arg| {
                                    (arg, scope.clone(), depth + 1, false, inside_query)
                                }),
                            );
                            todo.push((ir.def(def).body, called, depth + 1, false, inside_query));
                            continue;
                        }
                    },
                    op => op,
                };
                let standard = match op.clone() {
                    OpRef::Std(s) => Some(s),
                    OpRef::Def(d) => {
                        let leaf = self.recursive_leaf(&scope, d);
                        let d = self.checked_definition(e, d)?;
                        let def = ir.def(d);
                        // A configured or start-up-fixed value is a leaf.
                        if !leaf
                            && self.unexpanded(d)
                            && self.whole_operand(e, &scope, inside_query)
                        {
                            continue;
                        }
                        if !ev.is_value_override(d) && !ev.startup_fixed(d) && def.std.is_none() {
                            let sc = if inspect_only {
                                if ev.is_recursive(d)
                                    || args.iter().any(|arg| matches!(arg, Arg::Op { .. }))
                                {
                                    return Err(self.refused_use(
                                        e,
                                        "recursive/higher-order configured argument",
                                    ));
                                }
                                todo.extend(args.iter().filter_map(|arg| match arg {
                                    Arg::Expr { expr, .. } => {
                                        Some((*expr, scope.clone(), depth + 1, false, inside_query))
                                    }
                                    Arg::Op { .. } => None,
                                }));
                                ev.scope_apply(&scope, d, args)
                                    .map_err(|error| self.refused_evaluation(e, error, ""))?
                            } else if leaf {
                                // A recursive leaf is evaluated whole; only
                                // its actuals are checked.
                                for arg in args {
                                    let expr = match arg {
                                        Arg::Expr { expr, .. } => expr,
                                        Arg::Op { op, .. } => {
                                            self.operator_context(e, op, &scope, depth + 1)?;
                                            continue;
                                        }
                                    };
                                    todo.push((
                                        *expr,
                                        scope.clone(),
                                        depth + 1,
                                        false,
                                        inside_query,
                                    ));
                                }
                                continue;
                            } else {
                                self.scoped_call(e, &scope, d, args, depth + 1)?
                            };
                            todo.push((def.body, sc, depth + 1, query_allowed, inside_query));
                            continue;
                        }
                        def.std
                    }
                    OpRef::Param(local) => {
                        if inspect_only {
                            return Err(self.refused(
                                e,
                                "operator parameter in configured predicate argument",
                            ));
                        }
                        if self
                            .native_parameter(e, &scope, local, args, depth + 1)?
                            .is_some()
                        {
                            continue;
                        }
                        let Some((def, called)) =
                            self.parameter_call(e, &scope, local, args, depth + 1)?
                        else {
                            if self.whole_operand(e, &scope, inside_query) {
                                continue;
                            }
                            return Err(self.refused(e, "captured primed ENABLED source"));
                        };
                        todo.push((
                            ir.def(def).body,
                            called,
                            depth + 1,
                            query_allowed,
                            inside_query,
                        ));
                        continue;
                    }
                    OpRef::Const(constant) => {
                        let (def, called) =
                            self.configured_call(e, &scope, constant, args, depth + 1)?;
                        todo.push((ir.def(def).body, called, depth + 1, false, inside_query));
                        continue;
                    }
                    _ => None,
                };
                if standard == Some(StdOp::TlcTLCGet) {
                    return Err(self.refused_use(e, "TLCGet requires the liveness search host"));
                }
                if args.iter().any(|arg| matches!(arg, Arg::Op { .. }))
                    && self.whole_operand(e, &scope, inside_query)
                {
                    continue;
                }
                if inspect_only && args.iter().any(|arg| matches!(arg, Arg::Op { .. })) {
                    return Err(self.refused(e, "higher-order configured predicate argument"));
                }
                if matches!(
                    standard,
                    Some(StdOp::SequencesSelectSeq | StdOp::FiniteSetsExtQuantify)
                ) {
                    let mut work = self.limits.expansion_steps.saturating_sub(self.steps);
                    let (sequence, bodies) = ev
                        .scope_collection_predicate(&scope, &op, args, &mut work)
                        .map_err(|error| self.refused_evaluation(e, error, ""))?
                        .ok_or_else(|| self.refused(e, "SelectSeq callback context/level"))?;
                    self.steps = self.limits.expansion_steps - work;
                    for (body, captured) in bodies {
                        // Each original captured body is checked for its actual
                        // level and queued for the ordinary pure-source walk.
                        if self.scoped_level(body, &captured, depth + 1)? > Level::Action {
                            return Err(self.refused(e, "SelectSeq callback context/level"));
                        }
                        todo.push((body, captured, depth + 1, false, inside_query));
                    }
                    todo.push((sequence, scope.clone(), depth + 1, false, inside_query));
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
                    let mut work = self.limits.expansion_steps.saturating_sub(self.steps);
                    let native = ev
                        .scope_native_operator_analysis(&scope, function, &mut work)
                        .map_err(|error| self.refused_evaluation(e, error, ""))?;
                    self.steps = self.limits.expansion_steps - work;
                    if matches!(native, Some(StdOp::IntegersPlus | StdOp::NaturalsPlus)) {
                        self.operator_context(e, function, &scope, depth + 1)?;
                        todo.extend(
                            n.expr.children().into_iter().map(|child| {
                                (child, scope.clone(), depth + 1, false, inside_query)
                            }),
                        );
                        continue;
                    }
                }
                if args.iter().any(|a| matches!(a, Arg::Op { .. })) {
                    return Err(self.refused(e, "higher-order predicate argument"));
                }
            }
            let query_allowed = query_allowed && !inspect_only && takes_values(&n.expr);
            todo.extend(
                n.expr
                    .children()
                    .into_iter()
                    .map(|c| (c, scope.clone(), depth + 1, query_allowed, inside_query)),
            );
        }
        Ok(())
    }

    fn special_atom(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        kind: AtomKind,
        test: AtomTest,
    ) -> Result<usize, PlanningError> {
        let index = self.atoms.len();
        self.atoms.push(PredicateAtom {
            pred: Pred::new(expr, scope.clone()),
            kind,
            test,
        });
        self.push(Node::Atom(Atom { kind, index }))
    }

    /// Runs `lower` with [`Self::argument`] set to `argument`.
    fn under<T>(&mut self, argument: bool, lower: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.argument, argument);
        let result = lower(self);
        self.argument = outer;
        result
    }

    /// Whether a state-level formula that contains `ENABLED` is taken apart by
    /// its connective. An `IF` whose guard asks `ENABLED` is not: only the
    /// branch it selects has to have a value.
    fn by_connective(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<bool, PlanningError> {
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
                let def = self.checked_definition(expr, *def)?;
                self.model.ir.def(def).std.is_none()
            }
            Expr::If { cond, .. } => self.scoped_level(*cond, scope, depth + 1)? <= Level::State,
            Expr::Quant { kind, bounds, .. } if *kind != QuantKind::Choose => {
                for bound in bounds {
                    if let Some(domain) = bound.domain
                        && self.scoped_level(domain, scope, depth + 1)? != Level::Constant
                    {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }

    /// The action and subscript of a `<<A>>_v` written under a temporal
    /// operator. TLC's `Liveness.astToLive` gives it its own atom, whose
    /// `LNAction.eval` reads `v` in both states before `A`, so a `v` without
    /// a value is an error also where `A` is false. `[A]_v`, and an action
    /// that is an operator's argument, stay whole, and `A` comes first.
    fn written_step(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        level: Level,
        depth: usize,
    ) -> Result<Option<(ExprId, ExprId)>, PlanningError> {
        let Expr::StepAngle { action, sub } = *self.model.ir.expr(expr) else {
            return Ok(None);
        };
        if self.argument
            || level != Level::Action
            || self.scoped_level(sub, scope, depth)? > Level::State
        {
            return Ok(None);
        }
        Ok(Some((action, sub)))
    }

    #[allow(
        clippy::too_many_lines,
        reason = "explicit supported temporal constructors and refusal paths"
    )]
    fn expr(&mut self, expr: ExprId, scope: &Scope, depth: usize) -> Result<usize, PlanningError> {
        self.step()?;
        if depth > 256 {
            return Err(PlanningError::formula(
                self.model,
                self.root_expr,
                FormulaError::Limit("predicate lowering depth"),
            ));
        }
        let ir = &self.model.ir;
        let ev = &self.model.evaluator;
        let node = ir
            .nodes()
            .get(expr.index())
            .ok_or_else(|| self.refused(expr, "missing scoped expression"))?;
        // A start-up-fixed definition is a value here (`impure_after_startup`).
        if ev.impure_after_startup_in(expr, scope) || ev.scope_shares_side_effects(scope) {
            return Err(self.refused_use(expr, "effects or dynamic bindings in temporal planning"));
        }
        if let Expr::Subst { body, .. } = &node.expr {
            let sc = ev
                .scope_subst(scope, expr)
                .map_err(|e| self.refused_evaluation(expr, e, ""))?;
            return self.expr(*body, &sc, depth + 1);
        }
        if let Expr::SubstRef {
            decl,
            primed: false,
        } = &node.expr
            && let SlotView::Lazy(body, sc) = ev.scope_subst_slot(scope, *decl)
        {
            return self.under(true, |cx| cx.expr(body, &sc, depth + 1));
        }
        if let Expr::Let { body, .. } = &node.expr {
            let sc = ev
                .scope_let(scope, expr)
                .map_err(|e| self.refused_evaluation(expr, e, ""))?;
            return self.expr(*body, &sc, depth + 1);
        }
        if let Expr::Local(r) = &node.expr
            && let SlotView::Lazy(body, sc) = ev.scope_slot(scope, *r)
        {
            return self.under(true, |cx| cx.expr(body, &sc, depth + 1));
        }
        if let Expr::Apply {
            callee: OpRef::Def(d),
            args,
        } = &node.expr
        {
            let leaf = self.recursive_leaf(scope, *d);
            let d = self.checked_definition(expr, *d)?;
            let leaf = leaf || self.unexpanded(d) && self.whole(expr, scope).is_some();
            // TLC does not expand a recursive call at most action level
            // (`Liveness.astToLive`); a leaf is an atom below.
            if ir.def(d).std.is_none() && !ev.is_value_override(d) && !ev.startup_fixed(d) && !leaf
            {
                let sc = self.scoped_call(expr, scope, d, args, depth + 1)?;
                let saved = (self.nodes.len(), self.atoms.len());
                match self.expr(ir.def(d).body, &sc, depth + 1) {
                    // TLC catches actual nonrecursive operator conversion errors,
                    // then retains the original state/action call. Unsupported
                    // features and resource refusals must never use that fallback.
                    Err(PlanningError::Evaluation { .. })
                        if self.scoped_level(expr, scope, depth)? <= Level::Action =>
                    {
                        self.nodes.truncate(saved.0);
                        self.atoms.truncate(saved.1);
                    }
                    result => return result,
                }
            }
        }
        if let Expr::Apply {
            callee: OpRef::Param(local),
            args,
        } = &node.expr
            && self
                .native_parameter(expr, scope, *local, args, depth + 1)?
                .is_none()
            && let Some((def, called)) =
                self.parameter_call(expr, scope, *local, args, depth + 1)?
        {
            return self.under(true, |cx| cx.expr(ir.def(def).body, &called, depth + 1));
        }
        let level = self.scoped_level(expr, scope, depth)?;
        if let Expr::Not(child) = &node.expr
            && let Expr::Enabled(action) = ir.expr(*child)
        {
            // Pinned OPCODE_lnot falls back to one LNStateAST for this
            // state-level expression. Keep the source ~ENABLED expression,
            // but evaluate its pure action with the existing bounded search.
            self.pure_atom(*action, scope)?;
            return self.special_atom(
                expr,
                scope,
                AtomKind::State,
                AtomTest::NegatedEnabled { action: *action },
            );
        }

        if let Expr::If { cond, then, other } = &node.expr {
            // Liveness.astToLive attempts the guard at the empty state, then
            // converts guard/then/else in source order before level fallback.
            if self.scoped_level(*cond, scope, depth)? <= Level::Action {
                self.pure_atom(*cond, scope)?;
                match ev.eval_scoped(scope, *cond, &St::constant()) {
                    Ok(Value::Bool(chosen)) => {
                        return self.expr(if chosen { *then } else { *other }, scope, depth + 1);
                    }
                    Err(error) if error.class() != ErrorClass::Eval => {
                        return Err(self.refused_evaluation(*cond, error, "conditional guard: "));
                    }
                    _ => {}
                }
            }
            if level <= Level::Action {
                let saved = (self.nodes.len(), self.atoms.len());
                self.expr(*cond, scope, depth + 1)?;
                self.expr(*then, scope, depth + 1)?;
                self.expr(*other, scope, depth + 1)?;
                // Only the whole state/action IF is retained by TLC's final
                // level fallback. Temporary branch atoms cannot enter tagging.
                self.nodes.truncate(saved.0);
                self.atoms.truncate(saved.1);
            }
        }
        if level <= Level::Action {
            let children = match &node.expr {
                Expr::Junction { items, .. } => items.to_vec(),
                Expr::Not(child) => vec![*child],
                Expr::Implies(left, right) => vec![*left, *right],
                _ => Vec::new(),
            };
            if !children.is_empty() {
                let saved = (self.nodes.len(), self.atoms.len());
                for child in children {
                    self.expr(child, scope, depth + 1)?;
                }
                self.nodes.truncate(saved.0);
                self.atoms.truncate(saved.1);
            }
        }
        // Keep established state-level temporal lowering (including direct
        // queries through INSTANCE scopes). Only action-level Boolean bodies
        // need one atom to preserve reached nested-query error ordering.
        if level <= Level::Action
            && !node.effects.intersects(Effects::TEMPORAL)
            && (!node.effects.contains(Effects::USES_ENABLED)
                || self.scoped_level_mode(expr, scope, depth, true)? == Level::Action)
        {
            self.pure_atom(expr, scope)?;
            if let Some((action, sub)) = self.written_step(expr, scope, level, depth)? {
                return self.special_atom(
                    action,
                    scope,
                    AtomKind::Action,
                    AtomTest::Nonstuttering { sub },
                );
            }
            if level == Level::Constant {
                let b = self.bool_constant(expr, scope)?;
                return self.push(Node::Bool(b));
            }
            let kind = if level == Level::Action {
                AtomKind::Action
            } else {
                AtomKind::State
            };
            let index = self.atoms.len();
            self.atoms.push(PredicateAtom {
                pred: Pred::new(expr, scope.clone()),
                kind,
                test: AtomTest::Predicate,
            });
            return self.push(Node::Atom(Atom { kind, index }));
        }
        // A value that an `ENABLED` decides, such as `(ENABLED A) = b`, is one
        // atom of its state. TLC evaluates it with `Tool.eval` too.
        if level <= Level::Action
            && !node.effects.intersects(Effects::TEMPORAL)
            && takes_values(&node.expr)
            && !self.by_connective(expr, scope, depth)?
        {
            self.pure_atom(expr, scope)?;
            return self.special_atom(expr, scope, AtomKind::State, AtomTest::Predicate);
        }
        let depth = depth + 1;
        let n = match &node.expr {
            Expr::Always(c) => Node::Always(self.under(false, |cx| cx.expr(*c, scope, depth))?),
            Expr::Eventually(c) => {
                Node::Eventually(self.under(false, |cx| cx.expr(*c, scope, depth))?)
            }
            Expr::Not(c) => Node::Not(self.expr(*c, scope, depth)?),
            Expr::Junction { kind, items, .. } => {
                let cs = items
                    .iter()
                    .map(|e| self.expr(*e, scope, depth))
                    .collect::<Result<Vec<_>, _>>()?;
                if *kind == JunctionKind::And {
                    Node::And(cs)
                } else {
                    Node::Or(cs)
                }
            }
            Expr::Implies(a, b) | Expr::Equiv(a, b) | Expr::LeadsTo(a, b) => {
                if matches!(node.expr, Expr::Equiv(..)) && level > Level::Action {
                    self.equivalence.get_or_insert(expr);
                }
                let a = self.expr(*a, scope, depth)?;
                let b = self.expr(*b, scope, depth)?;
                let not_a = self.push(Node::Not(a))?;
                if matches!(node.expr, Expr::Equiv(..)) {
                    let not_b = self.push(Node::Not(b))?;
                    let both = self.push(Node::And(vec![a, b]))?;
                    let neither = self.push(Node::And(vec![not_a, not_b]))?;
                    Node::Or(vec![both, neither])
                } else if matches!(node.expr, Expr::LeadsTo(..)) {
                    let eventual = self.push(Node::Eventually(b))?;
                    let implication = self.push(Node::Or(vec![not_a, eventual]))?;
                    Node::Always(implication)
                } else {
                    Node::Or(vec![not_a, b])
                }
            }
            Expr::Quant { kind, body, .. } if *kind != QuantKind::Choose => {
                let scopes = self.finite_scopes(expr, scope, depth)?;
                let outer = self.equivalence.is_none();
                let children = scopes
                    .iter()
                    .map(|s| self.expr(*body, s, depth))
                    .collect::<Result<Vec<_>, _>>();
                // TLC's bounded `\E` conversion catches the 2213 of its body
                // and raises it again on the whole `\E`, so the outermost
                // enclosing `\E` is the location TLC names. `\A` does not.
                if outer && *kind == QuantKind::Exists && self.equivalence.is_some() {
                    self.equivalence = Some(expr);
                }
                let children = children?;
                if *kind == QuantKind::Forall {
                    Node::And(children)
                } else {
                    Node::Or(children)
                }
            }
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => {
                let d = self.checked_definition(expr, *d)?;
                let sc = self.scoped_call(expr, scope, d, args, depth)?;
                return self.expr(ir.def(d).body, &sc, depth);
            }
            Expr::Def(d) => {
                let d = self.checked_definition(expr, *d)?;
                if ev.is_value_override(d) || ev.is_recursive(d) || !ir.def(d).params.is_empty() {
                    return Err(self.refused_use(
                        expr,
                        "overridden, recursive or parameterized temporal definition",
                    ));
                }
                let sc = ev
                    .scope_enter(scope, d)
                    .map_err(|e| self.refused_evaluation(expr, e, ""))?;
                return self.expr(ir.def(d).body, &sc, depth);
            }
            Expr::Selected(c) | Expr::Label { body: c, .. } => return self.expr(*c, scope, depth),
            Expr::If { cond, then, other }
                if self.scoped_level(*cond, scope, depth)? == Level::Constant =>
            {
                self.pure_atom(*cond, scope)?;
                let branch = if self.bool_constant(*cond, scope)? {
                    *then
                } else {
                    *other
                };
                return self.expr(branch, scope, depth);
            }
            Expr::If { cond, then, other } => {
                if self.scoped_level_mode(*cond, scope, depth, true)? == Level::Action {
                    return Err(self.refused(
                        *cond,
                        "TLC liveness rejects action-level conditional guards",
                    ));
                }
                // Temporal truth is pointwise: C /\ T \/ ~C /\ E.
                let guard = self.expr(*cond, scope, depth)?;
                let yes = self.expr(*then, scope, depth)?;
                let no = self.expr(*other, scope, depth)?;
                let yes = self.push(Node::And(vec![guard, yes]))?;
                let not_guard = self.push(Node::Not(guard))?;
                let no = self.push(Node::And(vec![not_guard, no]))?;
                Node::Or(vec![yes, no])
            }
            Expr::Enabled(action) => {
                self.pure_atom(*action, scope)?;
                return self.special_atom(
                    *action,
                    scope,
                    AtomKind::State,
                    AtomTest::Enabled { sub: None },
                );
            }
            Expr::Wf { sub, action } | Expr::Sf { sub, action } => {
                if self.scoped_level(*sub, scope, depth)? > Level::State {
                    return Err(self.refused(*sub, "action-level fairness subscript"));
                }
                self.pure_atom(*action, scope)?;
                self.pure_scoped_mode(*sub, scope, depth, false, false)?;
                let en = self.special_atom(
                    *action,
                    scope,
                    AtomKind::State,
                    AtomTest::Enabled { sub: Some(*sub) },
                )?;
                let action = self.special_atom(
                    *action,
                    scope,
                    AtomKind::Action,
                    AtomTest::Nonstuttering { sub: *sub },
                )?;
                let disabled = self.push(Node::Not(en))?;
                if matches!(node.expr, Expr::Wf { .. }) {
                    // Pinned astToLive WF shape: []<>(~ENABLED <A>_v \/ <A>_v).
                    let disjunction = self.push(Node::Or(vec![disabled, action]))?;
                    let eventual = self.push(Node::Eventually(disjunction))?;
                    return self.push(Node::Always(eventual));
                }
                let recurring = self.push(Node::Eventually(action))?;
                let recurring = self.push(Node::Always(recurring))?;
                let all = self.push(Node::Always(disabled))?;
                let not_enabled = self.push(Node::Eventually(all))?;
                Node::Or(vec![not_enabled, recurring])
            }
            other => {
                return Err(self.refused(expr, format!("temporal constructor {}", other.tag())));
            }
        };
        self.push(n)
    }
}

/// Lowers a pure bound temporal predicate into the language kernel, retaining
/// each atom's scope. Supports boolean combinations, `[]`, `<>`, `~>`, pure
/// constant conditionals, direct ENABLED, WF/SF over pure actions and
/// state-level subscripts, finite constant domains and temporal definitions
/// with pure constant/state arguments, plus action arguments to value helpers. Planning alone
/// does not validate a behavior or enable model-checking liveness. Numeric
/// constant operands and constant evaluation failures retain TLC's evaluation
/// errors. Constant-evaluable `IF` guards select their branch; state/action calls
/// whose bodies fail constant conversion remain whole atoms. Unsupported scopes
/// and effects are refused before they can execute.
///
/// # Errors
/// Effects, nested opaque ENABLED, dynamic/opaque scopes, unsupported temporal
/// constructors, constant evaluation failures and explicit construction bounds.
pub fn lower(model: &Model, pred: &Pred, limits: Limits) -> Result<Plan, PlanningError> {
    lower_role(model, pred, limits, &mut None)
}

/// [`lower`], recording in `equivalence` the first temporal-level `<=>` met
/// before the conversion finished or failed.
fn lower_role(
    model: &Model,
    pred: &Pred,
    limits: Limits,
    equivalence: &mut Option<ExprId>,
) -> Result<Plan, PlanningError> {
    let mut cx = Lower {
        memo: memo::Memo::new(&model.evaluator),
        model,
        limits,
        nodes: Vec::new(),
        atoms: Vec::new(),
        steps: 0,
        root_expr: pred.expr,
        root_scope: Some(pred.scope.clone()),
        equivalence: None,
        undecided: None,
        argument: false,
    };
    model
        .evaluator
        .validate_model_context(&model.ir, &model.names)
        .map_err(|e| cx.refused(pred.expr, e.to_string()))?;
    model
        .evaluator
        .validate_predicate(&pred.scope, pred.expr)
        .map_err(|e| cx.refused(pred.expr, e.to_string()))?;
    let root = cx.expr(pred.expr, &pred.scope, 0);
    *equivalence = cx.equivalence;
    let formula =
        Formula::new(cx.nodes, root?).map_err(|e| PlanningError::formula(model, pred.expr, e))?;
    Ok(Plan {
        formula,
        atoms: cx.atoms,
        missing: Vec::new(),
    })
}

/// Whether the predicate of `atom` contains an action: `None` where that is
/// not decided. An atom's kind says how to evaluate it, and an action kind
/// serves an undecided one too.
pub(crate) fn contains_action(model: &Model, atom: &PredicateAtom, limits: Limits) -> Option<bool> {
    if atom.kind == AtomKind::State || atom.test != AtomTest::Predicate {
        return Some(atom.kind == AtomKind::Action);
    }
    let mut cx = Lower {
        memo: memo::Memo::new(&model.evaluator),
        model,
        limits,
        nodes: Vec::new(),
        atoms: Vec::new(),
        steps: 0,
        root_expr: atom.pred.expr,
        root_scope: Some(atom.pred.scope.clone()),
        equivalence: None,
        undecided: Some(false),
        argument: false,
    };
    let level = cx
        .scoped_level_mode(atom.pred.expr, &atom.pred.scope, 0, true)
        .ok()?;
    match level {
        Level::Constant | Level::State => Some(false),
        _ if cx.undecided == Some(true) => None,
        _ => Some(true),
    }
}

/// TLC's start-up view of a model's temporal formulas: each fairness
/// conjunct and then each temporal property converted on its own, in TLC's
/// conversion order.
pub(crate) enum Roles {
    /// Every role converted.
    Plans(Vec<Plan>),
    /// The first temporal-level `<=>` in conversion order, where TLC stops
    /// with 2213. Conversion stops there, so a role dive cannot plan later
    /// does not hide it.
    Equivalence(Source),
}

/// Converts the roles in TLC's order, stopping at the first temporal-level
/// `<=>`.
pub(crate) fn lower_roles(model: &Model, limits: Limits) -> Result<Roles, PlanningError> {
    let mut plans = Vec::new();
    for role in model.temporals.iter().chain(&model.implied_temporals) {
        let mut equivalence = None;
        let plan = lower_role(model, &role.pred, limits, &mut equivalence);
        if let Some(expr) = equivalence {
            return Ok(Roles::Equivalence(Source::new(model, expr)));
        }
        plans.push(plan?);
    }
    Ok(Roles::Plans(plans))
}

/// Plans the behavior temporal conjuncts AND the negation of one property.
/// An accepting behavior of this formula is a counterexample candidate.
/// The same pure subset and resource limits as [`lower`] apply to the whole
/// combined formula; unsupported behavior conjuncts cannot be dropped.
///
/// # Errors
/// Any named planning refusal or construction bound in a behavior conjunct
/// or the requested property.
pub fn lower_violation(
    model: &Model,
    property: &Pred,
    limits: Limits,
) -> Result<Plan, PlanningError> {
    let mut cx = Lower {
        memo: memo::Memo::new(&model.evaluator),
        model,
        limits,
        nodes: Vec::new(),
        atoms: Vec::new(),
        steps: 0,
        root_expr: property.expr,
        root_scope: Some(property.scope.clone()),
        equivalence: None,
        undecided: None,
        argument: false,
    };
    let mut conjuncts = Vec::new();
    for behavior in &model.temporals {
        cx.root_expr = behavior.pred.expr;
        cx.root_scope = Some(behavior.pred.scope.clone());
        conjuncts.push(cx.expr(behavior.pred.expr, &behavior.pred.scope, 0)?);
    }
    cx.root_expr = property.expr;
    cx.root_scope = Some(property.scope.clone());
    let property = cx.expr(property.expr, &property.scope, 0)?;
    conjuncts.push(cx.push(Node::Not(property))?);
    let root = cx.push(Node::And(conjuncts))?;
    let formula =
        Formula::new(cx.nodes, root).map_err(|e| PlanningError::formula(model, cx.root_expr, e))?;
    Ok(Plan {
        formula,
        atoms: cx.atoms,
        missing: Vec::new(),
    })
}

/// Converts fairness once and then every claim in original order, before any
/// normalization/tableau work. Reused prefixes retain their actual atom scopes.
pub(crate) fn lower_claims(
    model: &Model,
    properties: &[Pred],
    limits: Limits,
) -> Result<Vec<Plan>, PlanningError> {
    lower_frozen_claims(model, properties, limits).map(|(plans, _)| plans)
}

/// Original configured claims keep their own conversion, separate from startup
/// temporal roles. Only the literal cloned behavior prefix receives tokens.
pub(crate) fn lower_original_claims(
    model: &Model,
    limits: Limits,
) -> Result<(Vec<Plan>, Option<FrozenPrefix>), PlanningError> {
    let claims = model
        .property_claims()
        .iter()
        .map(|p| p.pred.clone())
        .collect::<Vec<_>>();
    lower_frozen_claims(model, &claims, limits)
}

fn lower_frozen_claims(
    model: &Model,
    properties: &[Pred],
    limits: Limits,
) -> Result<(Vec<Plan>, Option<FrozenPrefix>), PlanningError> {
    let mut cx = Lower {
        memo: memo::Memo::new(&model.evaluator),
        model,
        limits,
        nodes: Vec::new(),
        atoms: Vec::new(),
        steps: 0,
        root_expr: properties.first().map_or(ExprId(0), |p| p.expr),
        root_scope: properties.first().map(|p| p.scope.clone()),
        equivalence: None,
        undecided: None,
        argument: false,
    };
    let mut fairness = Vec::new();
    for behavior in &model.temporals {
        cx.root_expr = behavior.pred.expr;
        cx.root_scope = Some(behavior.pred.scope.clone());
        fairness.push(cx.expr(behavior.pred.expr, &behavior.pred.scope, 0)?);
    }
    // Only an actual behavior prefix receives a token; property-owned atoms
    // never do, even when their expressions repeat a prefix atom's.
    let frozen = if cx.atoms.is_empty() {
        None
    } else {
        NEXT_FROZEN_PREFIX
            .try_update(
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |next| next.checked_add(1),
            )
            .ok()
            .map(|owner| FrozenPrefix {
                owner,
                atoms: cx.atoms.len(),
            })
    };
    let plans = properties
        .iter()
        .map(|property| {
            let mut claim = Lower {
                memo: memo::Memo::new(&model.evaluator),
                model,
                limits,
                nodes: cx.nodes.clone(),
                atoms: cx.atoms.clone(),
                steps: cx.steps,
                root_expr: property.expr,
                root_scope: Some(property.scope.clone()),
                equivalence: None,
                undecided: None,
                argument: false,
            };
            let property = claim.expr(property.expr, &property.scope, 0)?;
            let mut conjuncts = fairness.clone();
            conjuncts.push(claim.push(Node::Not(property))?);
            let root = claim.push(Node::And(conjuncts))?;
            let formula = Formula::new(claim.nodes, root)
                .map_err(|e| PlanningError::formula(model, claim.root_expr, e))?;
            Ok(Plan {
                formula,
                atoms: claim.atoms,
                missing: Vec::new(),
            }
            .with_unread(cx.atoms.len()))
        })
        .collect::<Result<Vec<_>, PlanningError>>()?;
    Ok((plans, frozen))
}

#[cfg(test)]
mod planning_tests;

#[cfg(test)]
mod atom_error_tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    #[allow(clippy::expect_used, reason = "actual evaluator regression assertions")]
    fn detailed_evaluation_distinguishes_core_general_from_synthesized_nonboolean() {
        let source = "---- MODULE AtomOrigin ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Value == x'
Core == [a |-> 0] = <<0, 0>>
====
";
        let analysis =
            dive_sema::analyze_source("AtomOrigin.tla", source, &dive_sema::Options::default());
        assert!(analysis.accepted(), "{analysis:?}");
        let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
        let config = dive_config::parse(
            "INIT Init
NEXT Next
",
        )
        .into_config()
        .expect("config");
        let model = dive_model::bind(ir, &config, &dive_model::BindOptions::tlc()).expect("model");
        let st = St::action(
            Arc::from([Some(Value::Int(0))]),
            Arc::from([Some(Value::Int(1))]),
        );
        for (name, is_core) in [("Value", false), ("Core", true)] {
            let definition = model.ir.root_def(name).expect("definition");
            let atom = PredicateAtom {
                pred: Pred::new(
                    model.ir.def(definition).body,
                    model.evaluator.scope(definition).expect("scope"),
                ),
                kind: AtomKind::Action,
                test: AtomTest::Predicate,
            };
            let detailed = atom
                .evaluate_detailed(&model, &st)
                .expect_err("actual failure");
            assert_eq!(matches!(&detailed, AtomError::Core(_)), is_core);
            let error = detailed.into_error();
            assert_eq!(error.class(), dive_eval::ErrorClass::Eval);
            assert_eq!(error.ec(), dive_eval::Ec::General);
            assert!(!error.is_eval_exception());
            let legacy = atom.evaluate(&model, &st).expect_err("legacy failure");
            assert_eq!(legacy.to_string(), error.to_string());
            assert_eq!((legacy.class(), legacy.ec()), (error.class(), error.ec()));
        }
    }
}
