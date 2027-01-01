//! Three-valued truth of a temporal formula on a finite prefix.
//!
//! A prefix refutes a formula when the formula is false on every infinite
//! behavior that starts with it. Each position carries a `may` bit (some
//! extension can make the subformula true there) and a `must` bit (every
//! extension does). A state predicate is known at every position of the
//! prefix; an action predicate is unknown at the last position, whose
//! successor is not given; `[]`, `<>`, `~>`, `WF` and `SF` see an unknown
//! future after the last position. This is Kleene's strong three-valued
//! logic, so a definite answer holds for every extension: if `may` is false
//! at position 0, no extension satisfies the formula.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

use dive_eval::{ErrorClass, EvalError, Scope, SlotView};
use dive_ir::{Expr, ExprId, JunctionKind, Level, OpRef, QuantKind};
use dive_model::{Model, Pred};

use super::{TemporalError, Word, enabled_refusal, substitution_is_pure};
use crate::State;
use crate::enabled::{enabled, source_enabled};

/// The evaluation error that a claim places in one position.
#[derive(Clone, Copy)]
pub(super) struct Fault<'a> {
    claims: &'a dyn Fn(&EvalError) -> bool,
    /// The position: the last one, or the one before it for a claim about the
    /// last step.
    at: usize,
    /// Whether the claim is about the step from there, not the state.
    step: bool,
    /// The latest error of a part of the formula.
    raised: &'a RefCell<Option<EvalError>>,
    /// The values that earlier prefixes of the same graph found.
    known: Option<&'a Known<'a>>,
}

/// The values of the parts of a model's temporal formulas in the states and on
/// the steps of one graph ([`crate::temporal_error_matters_among`]).
#[derive(Debug, Default)]
pub struct PartValues {
    /// The value of a part in a state, or on the step to a second state, or
    /// the error the specification raises there.
    values: HashMap<(Part, usize, Option<usize>), Result<bool, EvalError>>,
    /// The states whose names are those of the model.
    named: HashSet<usize>,
}

/// A part of a formula: the formula, how many parts the walk through it meets
/// before this one, and whether the walk is about a step. The walk does not
/// depend on the states.
type Part = (usize, usize, bool);

/// [`PartValues`] for one prefix.
struct Known<'a> {
    ids: &'a [usize],
    values: RefCell<&'a mut PartValues>,
    /// The formula and the part that the walk meets next.
    at: Cell<(usize, usize)>,
}

impl Known<'_> {
    fn formula(&self, index: usize) {
        self.at.set((index, 0));
    }

    fn part(&self, step: bool) -> Part {
        let (formula, part) = self.at.get();
        self.at.set((formula, part + 1));
        (formula, part, step)
    }

    fn named(&self, position: usize) -> bool {
        self.values.borrow().named.contains(&self.ids[position])
    }
}

impl Fault<'_> {
    pub(super) fn note(&self, error: &EvalError) {
        *self.raised.borrow_mut() = Some(error.clone());
    }
}

/// Per-position truth over the prefix: `must[i]` implies `may[i]`.
struct Tri {
    may: Vec<bool>,
    must: Vec<bool>,
    /// Whether the value depends on a part that raises the claimed error.
    /// Such a part has the unknown value.
    dep: Vec<bool>,
}

impl Tri {
    fn known(values: Vec<bool>) -> Self {
        Self {
            may: values.clone(),
            dep: vec![false; values.len()],
            must: values,
        }
    }

    /// Values of an action-level atom: the last position's step is unknown.
    fn open_last(values: Vec<bool>) -> Self {
        let mut tri = Self::known(values);
        if let (Some(may), Some(must)) = (tri.may.last_mut(), tri.must.last_mut()) {
            *may = true;
            *must = false;
        }
        tri
    }

    fn unknown(n: usize) -> Self {
        Self {
            may: vec![true; n],
            must: vec![false; n],
            dep: vec![false; n],
        }
    }

    /// Adds a position with the value `known`, or an unknown one.
    fn push(&mut self, known: Option<bool>, depends: bool) {
        self.may.push(known.unwrap_or(true));
        self.must.push(known.unwrap_or(false));
        self.dep.push(depends);
    }

    fn not(self) -> Self {
        Self {
            may: self.must.into_iter().map(|b| !b).collect(),
            must: self.may.into_iter().map(|b| !b).collect(),
            dep: self.dep,
        }
    }

    /// Conjunction or disjunction. An operand matters where the other one
    /// does not decide the result.
    fn join(left: &Self, right: &Self, conjunction: bool) -> Self {
        let pairs = |x: &[bool], y: &[bool]| {
            x.iter()
                .zip(y)
                .map(|(a, b)| if conjunction { *a && *b } else { *a || *b })
                .collect()
        };
        let open = |t: &Self, i: usize| if conjunction { t.may[i] } else { !t.must[i] };
        Self {
            may: pairs(&left.may, &right.may),
            must: pairs(&left.must, &right.must),
            dep: (0..left.dep.len())
                .map(|i| (left.dep[i] && open(right, i)) || (right.dep[i] && open(left, i)))
                .collect(),
        }
    }

    fn implies(self, other: &Self) -> Self {
        Self::join(&self.not(), other, false)
    }

    /// `[]` (`always`) or `<>` over the prefix followed by an unknown future.
    fn future(self, always: bool) -> Self {
        let n = self.may.len();
        let mut dep = self.dep;
        if always {
            let mut may = self.may;
            for i in (0..n.saturating_sub(1)).rev() {
                may[i] = may[i] && may[i + 1];
                dep[i] = dep[i] || dep[i + 1];
            }
            for (dep, may) in dep.iter_mut().zip(&may) {
                *dep = *dep && *may;
            }
            Self {
                may,
                must: vec![false; n],
                dep,
            }
        } else {
            let mut must = self.must;
            for i in (0..n.saturating_sub(1)).rev() {
                must[i] = must[i] || must[i + 1];
                dep[i] = dep[i] || dep[i + 1];
            }
            for (dep, must) in dep.iter_mut().zip(&must) {
                *dep = *dep && !*must;
            }
            Self {
                may: vec![true; n],
                must,
                dep,
            }
        }
    }
}

/// Whether the finite prefix `states` refutes `formula`: no infinite
/// extension of it satisfies the formula at its first state. `Ok(false)`
/// means some extension may satisfy it, not that one does. Callers must
/// check separately that the prefix is a behavior prefix of the model.
///
/// ```
/// use std::sync::Arc;
/// use dive_trace::temporal::refutes_prefix;
/// use dive_model::Pred;
/// use dive_value::Value;
/// let src = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
///            Next == x' = x + 1\nP == (x = 0) => [](x < 2)\nQ == <>(x = 5)\n====\n";
/// let analysis = dive_sema::analyze_source("M.tla", src, &Default::default());
/// let ir = Arc::new(dive_ir::lower(&analysis)?);
/// let cfg = dive_config::parse("INIT Init\nNEXT Next\n").into_config().unwrap();
/// let model = dive_model::bind(ir, &cfg, &dive_model::BindOptions::dive())?;
/// let pred = |name| {
///     let d = model.ir.root_def(name).unwrap();
///     Pred::new(model.ir.def(d).body, model.evaluator.scope(d).expect("scope"))
/// };
/// let states: Vec<_> = (0..3).map(|i| Arc::from([Some(Value::Int(i))])).collect();
/// assert!(refutes_prefix(&model, &pred("P"), &states)?);
/// assert!(!refutes_prefix(&model, &pred("P"), &states[..2])?);
/// assert!(!refutes_prefix(&model, &pred("Q"), &states)?);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// # Errors
/// The refusals and errors of [`super::evaluate_lasso`].
pub fn refutes_prefix(
    model: &Model,
    formula: &Pred,
    states: &[State],
) -> Result<bool, TemporalError> {
    Ok(!truths(model, &[formula], 0, states, None)?[0].may[0])
}

/// [`refutes_prefix`], where a part of `formula` that raises an error of the
/// specification has an unknown value: `Ok(true)` means the formula is false
/// whatever that part is. `[]<>(<<1>>[x + 7] = 1) /\ x = 1` is false on a state
/// with `x = 0`.
///
/// # Errors
/// The other refusals and errors of [`super::evaluate_lasso`].
pub fn refutes_prefix_despite_errors(
    model: &Model,
    formula: &Pred,
    states: &[State],
) -> Result<bool, TemporalError> {
    let raised = RefCell::new(None);
    let fault = Fault {
        claims: &|_| false,
        at: states.len().saturating_sub(1),
        step: false,
        raised: &raised,
        known: None,
    };
    Ok(!truths(model, &[formula], 0, states, Some(fault))?[0].may[0])
}

/// A temporal formula of a model, by its index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TemporalRole {
    /// One of [`Model::implied_temporals`].
    Property(usize),
    /// One of [`Model::temporals`].
    Fairness(usize),
}

/// The first temporal property of `model`, among those `asks` accepts, that
/// depends on the prefix `states` on a part that raises an error `claims`
/// accepts in the last state, or on the last step when `step` is set. `known`
/// numbers the states and keeps the values of the parts for later calls. The
/// answer is the fairness condition when the part is in one. A property holds
/// under the fairness conditions, so one that is already false on the prefix
/// leaves nothing to depend on. A part that no property needs does not count:
/// the state a step leads to can decide the property too.
///
/// # Errors
/// The refusals and errors of [`super::evaluate_lasso`]. An error of the
/// specification leaves the value of its part unknown instead.
pub(crate) fn demands(
    model: &Model,
    states: &[State],
    step: bool,
    claims: &dyn Fn(&EvalError) -> bool,
    asks: &dyn Fn(usize) -> bool,
    known: Option<(&[usize], &mut PartValues)>,
) -> Result<Option<TemporalRole>, TemporalError> {
    let raised = RefCell::new(None);
    let at = states.len().checked_sub(if step { 2 } else { 1 });
    let at =
        at.ok_or_else(|| TemporalError::Invalid("a prefix without the claimed place".into()))?;
    let known = known.map(|(ids, values)| Known {
        ids,
        values: RefCell::new(values),
        at: Cell::new((0, 0)),
    });
    let fault = Fault {
        known: known.as_ref(),
        claims,
        at,
        step,
        raised: &raised,
    };
    let assumed: Vec<&Pred> = model.temporals.iter().map(|named| &named.pred).collect();
    let mut assumption = Tri::known(vec![true; states.len()]);
    let mut condition = None;
    for (i, truth) in truths(model, &assumed, 0, states, Some(fault))?
        .iter()
        .enumerate()
    {
        assumption = Tri::join(&assumption, truth, true);
        if truth.dep[0] {
            condition.get_or_insert(TemporalRole::Fairness(i));
        }
    }
    let refuted = assumption.not();
    let mut refusal = None;
    for (i, property) in model.implied_temporals.iter().enumerate() {
        if !asks(i) {
            continue;
        }
        let index = assumed.len() + i;
        match truths(model, &[&property.pred], index, states, Some(fault)) {
            Ok(truth) if truth[0].dep[0] && !refuted.must[0] => {
                return Ok(Some(TemporalRole::Property(i)));
            }
            Ok(truth) if refuted.dep[0] && !truth[0].must[0] => return Ok(condition),
            Ok(_) => {}
            Err(error @ TemporalError::Unsupported(_)) => {
                refusal.get_or_insert(error);
            }
            Err(error) => return Err(error),
        }
    }
    refusal.map_or(Ok(None), Err)
}

/// The truth of each of `formulas`, whose numbers in the model start at
/// `first`, over the prefix.
fn truths<'a>(
    model: &'a Model,
    formulas: &[&Pred],
    first: usize,
    states: &'a [State],
    fault: Option<Fault<'a>>,
) -> Result<Vec<Tri>, TemporalError> {
    model
        .evaluator
        .validate_model_context(&model.ir, &model.names)
        .map_err(|error| TemporalError::Unsupported(error.to_string()))?;
    for formula in formulas {
        model
            .evaluator
            .validate_predicate(&formula.scope, formula.expr)
            .map_err(TemporalError::from)?;
    }
    if model.has_runtime_names() {
        return Err(TemporalError::Unsupported(
            crate::RUNTIME_NAMES_UNSUPPORTED.to_owned(),
        ));
    }
    if states.is_empty() {
        return Err(TemporalError::Invalid("an empty prefix".into()));
    }
    if states
        .iter()
        .any(|s| s.len() != model.ir.vars().len() || s.iter().any(Option::is_none))
    {
        return Err(TemporalError::Invalid(
            "a prefix state does not assign every variable".into(),
        ));
    }
    let known = fault.and_then(|fault| fault.known);
    for (i, state) in states.iter().enumerate() {
        if known.is_some_and(|known| known.named(i)) {
            continue;
        }
        crate::trace::validate_state_names(model, state).map_err(TemporalError::Unsupported)?;
        if let Some(known) = known {
            known.values.borrow_mut().named.insert(known.ids[i]);
        }
    }
    let guard = crate::enabled::ComposeGuard::install(model);
    // The last state's own successor stands in for its unknown one; every
    // value read across that step is marked unknown below.
    let mut cx = Word {
        model,
        states,
        back_to: states.len() - 1,
        closing: None,
        cycle: None,
        cells: 0,
        stutters: None,
        argument: false,
        membership: super::membership::Membership::default(),
        levels: super::WalkMemo::default(),
        contexts: super::WalkMemo::default(),
        fault,
        missing: None,
        negated: false,
    };
    let truth = formulas
        .iter()
        .enumerate()
        .map(|(i, formula)| {
            if let Some(known) = known {
                known.formula(first + i);
            }
            cx.prefix(formula.expr, &formula.scope, 0)
        })
        .collect::<Result<Vec<_>, _>>();
    if matches!(truth, Err(TemporalError::Interrupted(_))) {
        return truth;
    }
    if guard.composed() {
        // A value found by a composition refuses every prefix that reads it.
        if let Some(known) = known {
            known.values.borrow_mut().values.clear();
        }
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

impl Word<'_> {
    /// [`Word::eval`]'s constructors in three-valued form.
    #[allow(
        clippy::too_many_lines,
        reason = "one explicit arm per supported temporal constructor, as in eval"
    )]
    fn prefix(&mut self, expr: ExprId, scope: &Scope, depth: usize) -> Result<Tri, TemporalError> {
        self.cells = self.cells.saturating_add(self.states.len());
        self.model.evaluator.poll_host_control()?;
        if depth > 256 || (self.fault.is_none() && self.cells > 1_000_000) {
            return Err(TemporalError::Unsupported(
                "temporal validation resource bound".into(),
            ));
        }
        let n = self.states.len();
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
            return self.prefix(*body, &sc, depth + 1);
        }
        if let Expr::SubstRef {
            decl,
            primed: false,
        } = &node.expr
            && let SlotView::Lazy(body, sc) = ev.scope_subst_slot(scope, *decl)
        {
            return self.under(true, |cx| cx.prefix(body, &sc, depth + 1));
        }
        if let Expr::Let { body, .. } = &node.expr {
            let sc = ev.scope_let(scope, expr).map_err(TemporalError::from)?;
            return self.prefix(*body, &sc, depth + 1);
        }
        if let Expr::Local(r) = &node.expr
            && let SlotView::Lazy(body, sc) = ev.scope_slot(scope, *r)
        {
            return self.under(true, |cx| cx.prefix(body, &sc, depth + 1));
        }
        if let Expr::Apply {
            callee: OpRef::Def(d),
            args,
        } = &node.expr
        {
            let leaf = self.recursive_leaf(scope, *d);
            let d = self.checked_definition(*d)?;
            if self.model.ir.def(d).std.is_none() && !ev.is_value_override(d) && !leaf {
                let sc = self.scoped_call(scope, d, args, depth + 1, &mut 0)?;
                return self.prefix(self.model.ir.def(d).body, &sc, depth + 1);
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
                return self.prefix_atom(expr, scope, depth);
            }
            let Some((def, called)) =
                self.parameter_call(expr, scope, *local, args, depth + 1, &mut 0)?
            else {
                return self.prefix_atom(expr, scope, depth);
            };
            let body = self.model.ir.def(def).body;
            return self.under(true, |cx| cx.prefix(body, &called, depth + 1));
        }
        if let Expr::StepAngle { action, sub } | Expr::StepBox { action, sub } = &node.expr {
            let boxed = matches!(node.expr, Expr::StepBox { .. });
            return self.positions(true, |cx| {
                cx.temporal_action(*action, *sub, scope, boxed, false)
            });
        }
        let level = self.scoped_level(expr, scope, depth, &mut 0)?;
        if level <= Level::Action
            && !node.effects.intersects(dive_ir::Effects::TEMPORAL)
            && (!node.effects.contains(dive_ir::Effects::USES_ENABLED)
                || self.scoped_level_mode(expr, scope, depth, &mut 0, true)? == Level::Action)
        {
            return self.prefix_atom(expr, scope, depth);
        }
        let child = depth + 1;
        match &node.expr {
            Expr::Enabled(action) => {
                let pred = Pred::new(*action, scope.clone());
                self.positions(false, |cx| cx.enabled_at_each(&pred, None))
            }
            Expr::Always(e) | Expr::Eventually(e) => Ok(self
                .under(false, |cx| cx.prefix(*e, scope, child))?
                .future(matches!(node.expr, Expr::Always(_)))),
            Expr::Not(e) => Ok(self.prefix(*e, scope, child)?.not()),
            Expr::Implies(a, b) => {
                let a = self.prefix(*a, scope, child)?;
                let b = self.prefix(*b, scope, child)?;
                Ok(a.implies(&b))
            }
            Expr::Equiv(a, b) => {
                let a = self.prefix(*a, scope, child)?;
                let b = self.prefix(*b, scope, child)?;
                let both = Tri::join(&a, &b, true);
                let neither = Tri::join(&a.not(), &b.not(), true);
                Ok(Tri::join(&both, &neither, false))
            }
            Expr::LeadsTo(a, b) => {
                let a = self.prefix(*a, scope, child)?;
                let b = self.prefix(*b, scope, child)?.future(false);
                Ok(a.implies(&b).future(true))
            }
            Expr::Junction { kind, items, .. } => {
                let conjunction = matches!(kind, JunctionKind::And);
                let mut values = Tri::known(vec![conjunction; n]);
                for item in items {
                    let rhs = self.prefix(*item, scope, child)?;
                    values = Tri::join(&values, &rhs, conjunction);
                }
                Ok(values)
            }
            Expr::Quant { kind, body, .. } if *kind != QuantKind::Choose => {
                let scopes = self.finite_scopes(expr, scope, child, &mut 0)?;
                let conjunction = *kind == QuantKind::Forall;
                let mut values = Tri::known(vec![conjunction; n]);
                for scope in scopes {
                    let rhs = self.prefix(*body, &scope, child)?;
                    values = Tri::join(&values, &rhs, conjunction);
                }
                Ok(values)
            }
            Expr::If { cond, then, other } => {
                if self.scoped_level(*cond, scope, child, &mut 0)? == Level::Action {
                    return Err(TemporalError::Unsupported(
                        "TLC liveness rejects action-level conditional guards".into(),
                    ));
                }
                let guard = self.prefix(*cond, scope, child)?;
                let yes = self.prefix(*then, scope, child)?;
                let no = self.prefix(*other, scope, child)?;
                let mut out = Tri::unknown(n);
                for i in 0..n {
                    out.may[i] = (guard.may[i] && yes.may[i]) || (!guard.must[i] && no.may[i]);
                    out.must[i] = (guard.must[i] && yes.must[i])
                        || (!guard.may[i] && no.must[i])
                        || (yes.must[i] && no.must[i]);
                    out.dep[i] = guard.dep[i]
                        || (yes.dep[i] && guard.may[i])
                        || (no.dep[i] && !guard.must[i]);
                }
                Ok(out)
            }
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => {
                let d = self.checked_definition(*d)?;
                let scope = self.scoped_call(scope, d, args, child, &mut 0)?;
                self.prefix(self.model.ir.def(d).body, &scope, child)
            }
            Expr::Def(d) => {
                let d = self.checked_definition(*d)?;
                if ev.is_value_override(d) || ev.is_recursive(d) {
                    return Err(TemporalError::Unsupported(
                        "overridden or recursive temporal definition".into(),
                    ));
                }
                let scope = ev.scope_enter(scope, d).map_err(TemporalError::from)?;
                self.prefix(self.model.ir.def(d).body, &scope, child)
            }
            Expr::Selected(e) | Expr::Label { body: e, .. } => self.prefix(*e, scope, child),
            Expr::Wf { sub, action } | Expr::Sf { sub, action } => {
                self.prefix_fairness(*action, *sub, scope)
            }
            other => Err(TemporalError::Unsupported(format!(
                "temporal constructor {}",
                other.tag()
            ))),
        }
    }

    /// Fairness constrains only the infinite future, so its truth is unknown.
    /// It depends on `ENABLED <<A>>_v` in every state and on `<<A>>_v` on
    /// every step.
    fn prefix_fairness(
        &mut self,
        action: ExprId,
        sub: ExprId,
        scope: &Scope,
    ) -> Result<Tri, TemporalError> {
        let n = self.states.len();
        let mut out = Tri::unknown(n);
        if let Some(fault) = self.fault {
            let part = if fault.step {
                self.under(false, |cx| {
                    cx.positions(true, |cx| {
                        cx.temporal_action(action, sub, scope, false, false)
                    })
                })?
            } else {
                let pred = Pred::new(action, scope.clone());
                self.positions(false, |cx| cx.enabled_at_each(&pred, Some(sub)))?
            };
            out.dep = vec![part.dep[fault.at]; n];
        }
        Ok(out)
    }

    fn prefix_atom(
        &mut self,
        expr: ExprId,
        scope: &Scope,
        depth: usize,
    ) -> Result<Tri, TemporalError> {
        let action = self.scoped_level(expr, scope, depth, &mut 0)? == Level::Action;
        self.positions(action, |cx| cx.atom(expr, scope))
    }

    /// `ENABLED` of `action` at every position.
    fn enabled_at_each(
        &self,
        action: &Pred,
        sub: Option<ExprId>,
    ) -> Result<Vec<bool>, TemporalError> {
        self.states
            .iter()
            .map(|state| {
                self.model.evaluator.poll_host_control()?;
                let Some(fault) = self.fault else {
                    return enabled(self.model, action, sub, state)
                        .map_err(|e| enabled_refusal(&e, ""));
                };
                source_enabled(self.model, action, sub, state).map_err(|e| {
                    fault.note(&e);
                    TemporalError::evaluation(e, "ENABLED: ")
                })
            })
            .collect()
    }

    /// The values that `part` finds at every position. The last one of an
    /// action is unknown. Under a claim, an error of the specification leaves
    /// the value of its position unknown, and the claimed one is what the
    /// value depends on.
    fn positions(
        &mut self,
        action: bool,
        part: impl Fn(&mut Self) -> Result<Vec<bool>, TemporalError>,
    ) -> Result<Tri, TemporalError> {
        let Some(fault) = self.fault else {
            let values = part(self)?;
            return Ok(if action {
                Tri::open_last(values)
            } else {
                Tri::known(values)
            });
        };
        let (states, back_to, closing) = (self.states, self.back_to, self.closing);
        let mut within = |from: usize, to: usize| {
            let next = states.get(to).or(closing);
            (self.states, self.back_to, self.closing) = (&states[from..to], 0, next);
            fault.raised.replace(None);
            let values = part(self);
            (self.states, self.back_to, self.closing) = (states, back_to, closing);
            match values {
                Err(TemporalError::Unsupported(reason)) => match fault.raised.take() {
                    Some(error) if error.class() == ErrorClass::Eval => Ok(Err(error)),
                    _ => Err(TemporalError::Unsupported(reason)),
                },
                values => values.map(Ok),
            }
        };
        // An action has no value at the last position, whose step is not given.
        let end = states.len() - usize::from(action);
        // Most parts have a value at every position before the claimed one.
        let mut tri = Tri::known(Vec::with_capacity(states.len()));
        let claimed = |i: usize, error: &EvalError| {
            i == fault.at && action == fault.step && (fault.claims)(error)
        };
        if let Some(known) = fault.known {
            let part = known.part(fault.step);
            for i in 0..end {
                let key = (part, known.ids[i], action.then(|| known.ids[i + 1]));
                let read = |value: &Result<bool, EvalError>| match value {
                    Ok(value) => (Some(*value), false),
                    Err(error) => (None, claimed(i, error)),
                };
                let kept = known.values.borrow().values.get(&key).map(read);
                let (value, depends) = if let Some(kept) = kept {
                    kept
                } else {
                    let value = within(i, i + 1)?.map(|values| values.first() == Some(&true));
                    let found = read(&value);
                    known.values.borrow_mut().values.insert(key, value);
                    found
                };
                tri.push(value, depends);
            }
            if action {
                tri.push(None, false);
            }
            return Ok(tri);
        }
        if fault.at > 0
            && let Ok(values) = within(0, fault.at)?
        {
            tri = Tri::known(values);
        }
        for i in tri.may.len()..end {
            match within(i, i + 1)? {
                Ok(values) => tri.push(values.first().copied(), false),
                Err(error) => {
                    tri.push(None, claimed(i, &error));
                }
            }
        }
        if action {
            tri.push(None, false);
        }
        Ok(tri)
    }
}
