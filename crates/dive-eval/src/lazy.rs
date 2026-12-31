//! Values TLC keeps lazy: functions it holds as lambdas (`FcnLambdaValue`) and
//! the set constructions it does not compute eagerly (`SetPredValue`,
//! `SetCupValue`, `SetCapValue`, `SetDiffValue`, `UnionValue`).
//!
//! Lazy sets live inside [`Value`]s through `dive-value`'s [`DeferredSet`]
//! hook. Lazy functions are evaluator values ([`crate::env::Ev::F`]): they can be
//! applied, have a domain and take `EXCEPT`s without being computed, exactly
//! as TLC's `FcnLambdaValue` (`tlc2/value/impl/FcnLambdaValue.java`).

use std::collections::HashMap;
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use dive_ir::{Expr, ExprId, OpRef};
use dive_value::{Ctx, DeferredKind, DeferredSet, Result as VResult, Value, ValueError, tlc};

use crate::core::Core;
use crate::env::{Env, Ev, St, Sv};
use crate::error::EvalError;

/// One bound group of a function constructor, with its evaluated domain.
#[derive(Clone, Debug)]
pub(crate) struct BoundVal {
    pub(crate) slots: Vec<usize>,
    pub(crate) tuple: bool,
    pub(crate) domain: Value,
}

/// One pending `EXCEPT` of a lazy function (TLC's `ValueExcept`): the path,
/// the position in it the function is at, and the new value.
#[derive(Clone, Debug)]
pub(crate) struct Except {
    pub(crate) path: Arc<[Value]>,
    pub(crate) idx: usize,
    pub(crate) value: Ev,
}

impl Except {
    pub(crate) fn current(&self) -> &Value {
        &self.path[self.idx]
    }

    pub(crate) fn is_last(&self) -> bool {
        self.idx + 1 == self.path.len()
    }

    pub(crate) fn advanced(&self) -> Self {
        Self {
            path: self.path.clone(),
            idx: self.idx + 1,
            value: self.value.clone(),
        }
    }
}

/// TLC's `FcnLambdaValue`: `[x \in S |-> e]` kept as a lambda, or a recursive
/// function `f[x \in S] == e`.
pub struct LazyFcn {
    pub(crate) core: Arc<Core>,
    /// The constructor node, for error locations.
    pub(crate) node: ExprId,
    /// Source attached to this actual receiver by diagnostic construction.
    /// `CallStackTool`'s returned-lambda copy deliberately does not retain it.
    pub(crate) source: Option<ExprId>,
    pub(crate) bounds: Vec<BoundVal>,
    pub(crate) body: ExprId,
    pub(crate) env: Env,
    pub(crate) st: St,
    /// The slot that names the function inside its own body (recursive
    /// functions).
    pub(crate) rec_slot: Option<usize>,
    /// The recursive function as it was defined, when this one is an update
    /// of it: what the name in the body means.
    pub(crate) defined: Option<Arc<LazyFcn>>,
    pub(crate) excepts: Vec<Except>,
    /// `fcnRcd`: the computed function, once materialized.
    pub(crate) materialized: Materialized,
    /// The elements applications have evaluated.
    pub(crate) applied: Applied,
}

/// The most elements all functions keep together ([`Applied`]).
const MAX_KEPT: usize = 1 << 16;

/// The most components an element that is kept has ([`small`]).
const MAX_COMPONENTS: usize = 8;

/// How many elements all functions keep.
static KEPT: AtomicUsize = AtomicUsize::new(0);

/// Elements of an unbuilt function that applications evaluated, kept from the
/// second application on where the element applies a captured function
/// ([`Core::applies_captured`]). TLC evaluates an element at each application,
/// so a chain `v1 == [k \in S |-> v0[k] + v0[k]]`, `v2 == ..` takes time
/// exponential in its length there. An element without effects has one value
/// in the state and environment the function captured.
#[derive(Debug, Default)]
pub(crate) struct Applied {
    asked: AtomicBool,
    /// The elements, where they can be kept: decided at the second
    /// application.
    kept: OnceLock<Option<Box<Kept>>>,
}

/// The kept elements of one function.
#[derive(Debug, Default)]
pub(crate) struct Kept(Mutex<Elements>);

#[derive(Debug, Default)]
struct Elements {
    /// The cache domain they were evaluated in.
    domain: u64,
    /// Each by its argument, a scalar or a tuple of scalars, and the control
    /// it was evaluated with.
    values: HashMap<(Value, u8), Ev>,
}

impl Drop for Elements {
    fn drop(&mut self) {
        KEPT.fetch_sub(self.values.len(), Ordering::Relaxed);
    }
}

/// Whether `v` is a scalar, or a set, tuple or record of a few scalars.
fn small(v: &Value) -> bool {
    let scalar = |v: &Value| !matches!(v, Value::Set(_) | Value::Fcn(_));
    match v {
        Value::Set(s) => {
            s.kind() == dive_value::SetKind::Enum
                && s.stored_elements()
                    .is_some_and(|e| e.len() <= MAX_COMPONENTS && e.iter().all(scalar))
        }
        Value::Fcn(f) => {
            f.len() <= MAX_COMPONENTS
                && (f.as_tuple().is_some_and(|t| t.iter().all(scalar))
                    || f.as_record()
                        .is_some_and(|r| r.iter().all(|(_, v)| scalar(v))))
        }
        _ => true,
    }
}

impl Applied {
    /// The kept elements, when the application of `f` to `arg` may use them.
    pub(crate) fn kept(&self, f: &LazyFcn, arg: &Value) -> Option<&Kept> {
        if !self.asked.swap(true, Ordering::Relaxed)
            || f.rec_slot.is_some()
            || crate::eq3::reading_active()
        {
            return None;
        }
        let keeps = || {
            f.st.enabled.is_none() && f.core.applies_captured(f.body) && f.core.without_effects()
        };
        self.kept
            .get_or_init(|| keeps().then(Box::default))
            .as_deref()
            .filter(|_| !matches!(arg, Value::Set(_)) && small(arg))
    }
}

impl Kept {
    /// The element kept in cache `domain`, if any.
    pub(crate) fn get(&self, domain: u64, arg: &Value, control: u8) -> Option<Ev> {
        let kept = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        (kept.domain == domain)
            .then(|| kept.values.get(&(arg.clone(), control)).cloned())
            .flatten()
    }

    /// Keeps an element evaluated in cache `domain`, if it is small and there
    /// is room.
    pub(crate) fn set(&self, domain: u64, arg: &Value, control: u8, element: &Ev) {
        if matches!(element, Ev::V(v) if !small(v)) {
            return;
        }
        let mut kept = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if kept.domain != domain {
            *kept = Elements {
                domain,
                values: HashMap::new(),
            };
        }
        if KEPT.fetch_add(1, Ordering::Relaxed) >= MAX_KEPT
            || kept
                .values
                .insert((arg.clone(), control), element.clone())
                .is_some()
        {
            KEPT.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

impl Core {
    /// Whether the element `body` of a function applies a function it
    /// captured, or passes something it captured to a defined operator: only such
    /// elements form chains whose cost grows with each use. Worked out once
    /// for each place in the specification.
    fn applies_captured(&self, body: ExprId) -> bool {
        let captured = |mut e: ExprId| {
            loop {
                match self.ir.expr(e) {
                    Expr::FcnApply { fcn, .. } => e = *fcn,
                    Expr::RecordSelect { record, .. } => e = *record,
                    Expr::Local(_) | Expr::SubstRef { .. } => return true,
                    _ => return false,
                }
            }
        };
        *self.applies_captured[body.index()].get_or_init(|| {
            let mut left = vec![body];
            while let Some(e) = left.pop() {
                let expr = self.ir.expr(e);
                match expr {
                    Expr::FcnApply { .. } if captured(e) => return true,
                    // `k + i` applies nothing it captured.
                    Expr::Apply {
                        callee: OpRef::Std(_) | OpRef::Builtin(_),
                        ..
                    } => {}
                    Expr::Apply { args, .. } => {
                        if args.iter().any(
                            |a| matches!(a, dive_ir::Arg::Expr { expr, .. } if captured(*expr)),
                        ) {
                            return true;
                        }
                    }
                    Expr::Let { defs, .. } => {
                        left.extend(defs.iter().map(|d| self.ir.def(*d).body));
                    }
                    _ => {}
                }
                expr.for_each_child(|child| left.push(child));
            }
            false
        })
    }

    /// Whether nothing in the specification acts on the run or reads what
    /// differs between two evaluations in one state. A function can capture
    /// expressions from anywhere, so one answer serves them all.
    fn without_effects(&self) -> bool {
        *self.without_effects.get_or_init(|| {
            let effects = dive_ir::Effects::IMPURE
                .union(dive_ir::Effects::LIVE_TLCGET)
                .union(dive_ir::Effects::READS_LEVEL);
            !self.impure_redirect()
                && !self
                    .ir
                    .nodes()
                    .iter()
                    .any(|n| n.effects.intersects(effects))
        })
    }
}

/// `fcnRcd`, kept per cache domain ([`crate::Host::expression_cache_domain`]):
/// ordinary evaluation (domain 0) shares one value set at most once, as TLC
/// does; evaluation under another domain (independent replay) keeps its own,
/// so neither supplies the other's answer.
#[derive(Debug, Default)]
pub(crate) struct Materialized {
    ordinary: OnceLock<Value>,
    foreign: Mutex<Option<(u64, Value)>>,
}

impl Clone for Materialized {
    fn clone(&self) -> Self {
        Self {
            ordinary: self.ordinary.clone(),
            foreign: Mutex::new(
                self.foreign
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clone(),
            ),
        }
    }
}

impl Materialized {
    /// The function materialized in cache `domain`, if any.
    pub(crate) fn get(&self, domain: u64) -> Option<Value> {
        if domain == 0 {
            return self.ordinary.get().cloned();
        }
        let foreign = self.foreign.lock().unwrap_or_else(PoisonError::into_inner);
        foreign
            .as_ref()
            .and_then(|(d, v)| (*d == domain).then(|| v.clone()))
    }

    /// Records the function materialized in cache `domain`.
    pub(crate) fn set(&self, domain: u64, v: Value) {
        if crate::eq3::reading_active() {
            return;
        }
        if domain == 0 {
            let _ = self.ordinary.set(v);
        } else {
            let mut foreign = self.foreign.lock().unwrap_or_else(PoisonError::into_inner);
            if foreign.as_ref().is_none_or(|(d, _)| *d != domain) {
                *foreign = Some((domain, v));
            }
        }
    }
}

impl fmt::Debug for LazyFcn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LazyFcn")
            .field("node", &self.node)
            .field("bounds", &self.bounds)
            .field("excepts", &self.excepts.len())
            .finish_non_exhaustive()
    }
}

impl LazyFcn {
    /// The number of arguments (`FcnParams.length()`).
    pub(crate) fn arity(&self) -> usize {
        self.bounds
            .iter()
            .map(|b| if b.tuple { 1 } else { b.slots.len() })
            .sum()
    }

    /// A copy with one more `EXCEPT` (`FcnLambdaValue.takeExcept`).
    pub(crate) fn with_except(self: &Arc<Self>, ex: Except) -> Arc<Self> {
        let mut excepts = self.excepts.clone();
        excepts.push(ex);
        Arc::new(Self {
            core: self.core.clone(),
            node: self.node,
            source: None,
            bounds: self.bounds.clone(),
            body: self.body,
            env: self.env.clone(),
            st: self.st.clone(),
            rec_slot: self.rec_slot,
            defined: self
                .rec_slot
                .map(|_| self.defined.as_ref().unwrap_or(self).clone()),
            excepts,
            materialized: Materialized::default(),
            applied: Applied::default(),
        })
    }

    /// The environment for evaluating the body: the captured one, with the
    /// recursive name bound to the function as it was defined. An `EXCEPT`
    /// changes entries of the function, not what its definition says.
    pub(crate) fn body_env(self: &Arc<Self>) -> Env {
        let mut env = self.env.clone();
        if let Some(slot) = self.rec_slot {
            let defined = self.defined.as_ref().unwrap_or(self);
            env.bind(slot, Sv::Fcn(defined.clone()));
        }
        env
    }

    /// CallStackTool.eval's lambda copy: rebind the tool, not the source field.
    pub(crate) fn diagnostic_copy(self: &Arc<Self>) -> Arc<Self> {
        Arc::new(Self {
            core: self.core.clone(),
            node: self.node,
            source: None,
            bounds: self.bounds.clone(),
            body: self.body,
            env: self.env.clone(),
            st: self.st.diagnostic(),
            rec_slot: self.rec_slot,
            defined: self.defined.as_ref().map(Self::diagnostic_copy),
            excepts: self.excepts.clone(),
            materialized: self.materialized.clone(),
            applied: Applied::default(),
        })
    }
}

// ---------------------------------------------------------------------------------
// Deferred sets
// ---------------------------------------------------------------------------------

/// `{x \in S : P}` over a set TLC cannot reduce (`SetPredValue`).
pub(crate) struct Filter {
    pub(crate) core: Arc<Core>,
    pub(crate) node: ExprId,
    pub(crate) slots: Vec<usize>,
    pub(crate) tuple: bool,
    pub(crate) in_val: Value,
    pub(crate) pred: ExprId,
    pub(crate) env: Env,
    pub(crate) st: St,
}

impl fmt::Debug for Filter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Filter")
            .field("node", &self.node)
            .finish_non_exhaustive()
    }
}

/// Converts an evaluation error into the value layer's error type, keeping
/// it recoverable on the other side ([`crate::core::unwrap_deferred`]).
pub(crate) fn to_value_error(e: EvalError) -> ValueError {
    crate::error::stash(e)
}

/// Keeps the elements of a lazy set from outliving the reading they are
/// listed under (ADR 0172): the next one may identify others.
fn note_reading() {
    if crate::eq3::reading_active() {
        dive_value::readings::note_uncacheable();
    }
}

impl DeferredSet for Filter {
    fn kind(&self) -> DeferredKind {
        DeferredKind::Filter
    }

    fn elements(&self, _ctx: Ctx) -> VResult<Vec<Value>> {
        note_reading();
        self.core
            .filter_elements(self)
            .map_err(|error| to_value_error(error.in_lazy_elements(true)))
    }

    fn member(&self, elem: &Value, _ctx: Ctx) -> Option<VResult<bool>> {
        Some(self.core.filter_member(self, elem).map_err(to_value_error))
    }

    fn key(&self) -> Vec<Value> {
        vec![self.in_val.clone(), Value::Int(i64::from(self.pred.0))]
    }

    // Its elements are those of a set whose identity is settled (ADR 0172).
    fn identity_settled(&self) -> bool {
        self.core.opts.comparisons == crate::options::Comparisons::Tla
    }

    fn defer_hash(&self) -> bool {
        true
    }

    fn enumeration_bound(&self, ctx: Ctx) -> Option<u64> {
        match &self.in_val {
            Value::Set(base) => base.enumeration_bound(ctx),
            _ => None,
        }
    }

    fn as_any(&self) -> Option<&dyn std::any::Any> {
        Some(self)
    }
}

/// `S \cup T`, `S \cap T`, `S \ T` of sets TLC keeps lazy.
pub(crate) struct SetOp {
    pub(crate) core: Arc<Core>,
    pub(crate) kind: DeferredKind,
    pub(crate) a: Value,
    pub(crate) b: Value,
}

impl fmt::Debug for SetOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SetOp")
            .field("kind", &self.kind)
            .finish_non_exhaustive()
    }
}

/// The operand visited by TLC's `SetPredValue.deepNormalize` method.
///
/// Only evaluator-owned filters are recognized. Direct
/// [`std::any::Any`] downcasts establish that authority without calling any
/// provider method, evaluating a predicate, or enumerating a set. The returned
/// operand is the bound set; the predicate and captured environment are not
/// visited. Lazy set operations are not admitted here because their additional
/// materialized-cache normalization contract is separate.
/// Unknown providers return `None` and must not be assumed safe to normalize.
#[must_use]
pub fn deferred_filter_normalization_operand(provider: &dyn DeferredSet) -> Option<&Value> {
    let any: &dyn std::any::Any = provider;
    if let Some(filter) = any.downcast_ref::<Filter>() {
        Some(&filter.in_val)
    } else {
        None
    }
}

/// The kind and operands of a lazy set operation that this evaluator owns,
/// without calling any provider method or evaluating either set.
pub(crate) fn set_op(set: &dive_value::Set) -> Option<(DeferredKind, &Value, &Value)> {
    let any: &dyn std::any::Any = set.as_deferred()?.as_ref();
    any.downcast_ref::<SetOp>()
        .map(|op| (op.kind, &op.a, &op.b))
}

impl SetOp {
    /// Membership in `S \cup T`, `S \cap T` or `S \ T` under TLA+
    /// comparisons (ADR 0172): each operand's membership through the
    /// kernel, combined strong-Kleene, so an open operand is the answer only
    /// when the other cannot decide.
    fn kleene_member(&self, elem: &Value) -> crate::error::Result<bool> {
        let core = &*self.core;
        let a = crate::tla_cmp::member(core, elem, &self.a);
        let decided = |r: &crate::error::Result<bool>, v: bool| matches!(r, Ok(x) if *x == v);
        match self.kind {
            DeferredKind::Cup => {
                if decided(&a, true) {
                    return Ok(true);
                }
                let b = crate::tla_cmp::member(core, elem, &self.b);
                kleene(a, b, true)
            }
            DeferredKind::Cap => {
                if decided(&a, false) {
                    return Ok(false);
                }
                let b = crate::tla_cmp::member(core, elem, &self.b);
                kleene(a, b, false)
            }
            _ => {
                if decided(&a, false) {
                    return Ok(false);
                }
                let b = crate::tla_cmp::member(core, elem, &self.b).map(|m| !m);
                kleene(a, b, false)
            }
        }
    }
}

/// Strong-Kleene disjunction (`absorbing` true) or conjunction (false) of
/// two results whose open errors (ADR 0172) are unknowns: `absorbing`
/// decides, both the other value decide, and otherwise the first open
/// error stands. Any other error is returned first.
fn kleene(
    a: crate::error::Result<bool>,
    b: crate::error::Result<bool>,
    absorbing: bool,
) -> crate::error::Result<bool> {
    match (a, b) {
        (Err(e), _) | (_, Err(e)) if !crate::eq3::is_open(&e) => Err(e),
        (Ok(x), _) | (_, Ok(x)) if x == absorbing => Ok(absorbing),
        (Ok(_), Ok(_)) => Ok(!absorbing),
        (Err(e), Err(f)) => {
            let mut open = crate::eq3::Open::default();
            open.note(e);
            open.note(f);
            Err(open
                .error()
                .unwrap_or_else(|| crate::eq3::undecided("a membership")))
        }
        (Err(e), _) | (_, Err(e)) => Err(e),
    }
}

impl DeferredSet for SetOp {
    fn kind(&self) -> DeferredKind {
        self.kind
    }

    fn elements(&self, _ctx: Ctx) -> VResult<Vec<Value>> {
        note_reading();
        self.core
            .setop_elements(self)
            .map_err(|error| to_value_error(error.in_lazy_elements(true)))
    }

    // Its elements come from operands listed with their identity settled
    // (ADR 0172), and a union's are identified together.
    fn identity_settled(&self) -> bool {
        self.core.opts.comparisons == crate::options::Comparisons::Tla
    }

    fn defer_hash(&self) -> bool {
        true
    }

    fn enumeration_bound(&self, ctx: Ctx) -> Option<u64> {
        let bound = |v: &Value| match v {
            Value::Set(s) => s.enumeration_bound(ctx),
            _ => None,
        };
        match self.kind {
            DeferredKind::Cup => Some(bound(&self.a)?.saturating_add(bound(&self.b)?)),
            DeferredKind::Cap | DeferredKind::Diff => bound(&self.a),
            _ => None,
        }
    }

    fn member(&self, elem: &Value, ctx: Ctx) -> Option<VResult<bool>> {
        if self.core.opts.comparisons == crate::options::Comparisons::Tla
            && matches!(
                self.kind,
                DeferredKind::Cup | DeferredKind::Cap | DeferredKind::Diff
            )
        {
            let answer = self.kleene_member(elem);
            return Some(crate::tla_cmp::beside_typed(self, elem, answer).map_err(to_value_error));
        }
        Some(match self.kind {
            DeferredKind::Cup => tlc::member(elem, &self.a, ctx).and_then(|m| {
                if m {
                    Ok(true)
                } else {
                    tlc::member(elem, &self.b, ctx)
                }
            }),
            DeferredKind::Cap => tlc::member(elem, &self.a, ctx).and_then(|m| {
                if m {
                    tlc::member(elem, &self.b, ctx)
                } else {
                    Ok(false)
                }
            }),
            DeferredKind::Diff => tlc::member(elem, &self.a, ctx).and_then(|m| {
                if m {
                    tlc::member(elem, &self.b, ctx).map(|n| !n)
                } else {
                    Ok(false)
                }
            }),
            DeferredKind::Union => self
                .core
                .union_member(&self.a, elem)
                .map_err(to_value_error),
            DeferredKind::Filter | DeferredKind::Map => Ok(false),
        })
    }

    fn key(&self) -> Vec<Value> {
        vec![self.a.clone(), self.b.clone()]
    }

    fn as_any(&self) -> Option<&dyn std::any::Any> {
        Some(self)
    }
}

#[cfg(test)]
#[path = "recursive_tests.rs"]
mod recursive_tests;
