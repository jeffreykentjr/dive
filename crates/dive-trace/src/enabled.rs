//! `ENABLED` and successor existence on a given state, decided by the
//! dive-eval evaluator's `ENABLED`. The validator replays and checks the
//! counterexample's states and steps itself; whether an action has some
//! successor is decided with the shared evaluator, with a pure bounded TLA
//! composition path and independent cache ownership.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use dive_eval::{Counter, Host, HostError, RunConfig};
use dive_ir::{ExprId, StdOp};
use dive_model::{Model, Pred};
use dive_value::{Ctx, Value};

use crate::State;

/// Why `ENABLED` could not be decided. A refusal is never a decision.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum EnabledError {
    /// A cooperative caller interruption, whose authority belongs to the driver.
    Interrupted(dive_eval::EvalError),
    /// A named feature or context the validator does not decide.
    Unsupported(String),
    /// A malformed state, or a TLC evaluation error raised by the search.
    Invalid(String),
    /// [`Self::Invalid`] for a set TLC cannot enumerate.
    NotEnumerable(String),
    /// A bug the evaluator reports in itself.
    Fault(String),
}

impl EnabledError {
    /// An error of the search that decides nothing.
    fn open(error: dive_eval::EvalError) -> Self {
        match error.class() {
            dive_eval::ErrorClass::Interrupted => Self::Interrupted(error),
            dive_eval::ErrorClass::Bug => Self::Fault(error.to_string()),
            _ => Self::Unsupported(error.to_string()),
        }
    }

    /// An error that the search for a successor raised.
    pub(crate) fn of_search(error: dive_eval::EvalError) -> Self {
        if error.is_not_enumerable() {
            Self::NotEnumerable(error.to_string())
        } else if error.class() == dive_eval::ErrorClass::Eval {
            Self::Invalid(error.to_string())
        } else {
            Self::open(error)
        }
    }

    /// Stable diagnostic code.
    #[must_use]
    pub fn code(&self) -> &'static str {
        match self {
            Self::Unsupported(_) => "DIVE-T0020",
            Self::Invalid(_) | Self::NotEnumerable(_) => "DIVE-T0021",
            Self::Interrupted(_) => "DIVE-T0022",
            Self::Fault(_) => "DIVE-T0023",
        }
    }
}

impl std::fmt::Display for EnabledError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: ENABLED: ", self.code())?;
        match self {
            Self::Unsupported(s) => write!(f, "unsupported {s}"),
            Self::Invalid(s) | Self::NotEnumerable(s) => write!(f, "invalid {s}"),
            Self::Fault(s) => f.write_str(s),
            Self::Interrupted(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for EnabledError {}

/// Whether `action` has a successor from `state`: `ENABLED action`, or with
/// `nonstuttering`, `ENABLED <<action>>_nonstuttering`, which is the
/// enabledness that `WF`/`SF` refer to. `nonstuttering` is an expression in
/// `action`'s scope.
///
/// ```
/// use std::sync::Arc;
/// use dive_model::Pred;
/// use dive_value::Value;
/// let src = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
/// let analysis = dive_sema::analyze_source("M.tla", src, &Default::default());
/// let ir = Arc::new(dive_ir::lower(&analysis)?);
/// let cfg = dive_config::parse("INIT Init\nNEXT Next\n").into_config().unwrap();
/// let model = dive_model::bind(ir, &cfg, &dive_model::BindOptions::tlc())?;
/// let next = model.next.clone().unwrap();
/// assert!(dive_trace::enabled::enabled(&model, &next, None, &Arc::from([Some(Value::from(1))]))?);
/// assert!(!dive_trace::enabled::enabled(&model, &next, None, &Arc::from([Some(Value::from(2))]))?);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// # Errors
/// A foreign or malformed model context, state or predicate; an evaluation
/// error or refusal during the search, including composition outside the pure
/// bounded TLA slice ([`crate::COMPOSITION_UNSUPPORTED`]); and a
/// string or model value created
/// after binding ([`crate::RUNTIME_NAMES_UNSUPPORTED`]), whatever the result.
pub fn enabled(
    model: &Model,
    action: &Pred,
    nonstuttering: Option<dive_ir::ExprId>,
    state: &State,
) -> Result<bool, EnabledError> {
    enabled_value(model, action, nonstuttering, state)?.map_err(EnabledError::of_search)
}

/// [`enabled`], with the error that the search itself raised apart from the
/// reasons why it decides nothing.
pub(crate) fn enabled_value(
    model: &Model,
    action: &Pred,
    nonstuttering: Option<ExprId>,
    state: &State,
) -> Result<Result<bool, dive_eval::EvalError>, EnabledError> {
    enabled_query(model, action, nonstuttering, state, false)
}

/// Whether the next-state relation `action` has a step from `state`, over the
/// variables of the root module ([`dive_eval::Evaluator::has_step`]).
pub(crate) fn deadlock_successor(
    model: &Model,
    action: &Pred,
    state: &State,
) -> Result<bool, EnabledError> {
    enabled_query(model, action, None, state, true)?.map_err(EnabledError::of_search)
}

fn enabled_query(
    model: &Model,
    action: &Pred,
    nonstuttering: Option<ExprId>,
    state: &State,
    deadlock: bool,
) -> Result<Result<bool, dive_eval::EvalError>, EnabledError> {
    model.validate_context().map_err(EnabledError::open)?;
    model
        .evaluator
        .validate_predicate(&action.scope, action.expr)
        .map_err(EnabledError::open)?;
    if let Some(sub) = nonstuttering {
        model
            .evaluator
            .validate_predicate(&action.scope, sub)
            .map_err(EnabledError::open)?;
    }
    if state.len() != model.ir.vars().len() || state.iter().any(Option::is_none) {
        return Err(EnabledError::Invalid(
            "state does not assign every variable".into(),
        ));
    }
    crate::trace::validate_state_names(model, state).map_err(EnabledError::Unsupported)?;
    // A search that prints, reads checker state or shares lazy side effects
    // with other evaluations is not a function of the given state.
    let impure = |e: dive_ir::ExprId| {
        model
            .ir
            .node(e)
            .effects
            .intersects(dive_ir::Effects::IMPURE)
    };
    // What the search for a deadlock's missing successor prints or writes to
    // a register changes neither the answer nor what this replay reports.
    let silent =
        deadlock && impure(action.expr) && crate::silent::only_silent(&model.ir, action.expr);
    // A simulation's `TLCGet("diameter")` is the trace's number, the same
    // for every successor the search considers (D-057): a read, refused by
    // the host wherever it does not know the number.
    let reads_diameter_only = |e: dive_ir::ExprId| impure_only_by_diameter(&model.ir, e);
    if (impure(action.expr) && !silent && !reads_diameter_only(action.expr))
        || nonstuttering.is_some_and(impure)
        || model.evaluator.scope_shares_side_effects(&action.scope)
    {
        return Err(EnabledError::Unsupported(
            "side effects or dynamically bound constants in ENABLED".into(),
        ));
    }
    let guard = ComposeGuard::with_effects(model, silent);
    let evaluator = &model.evaluator;
    let result = if deadlock {
        evaluator.has_step(&action.scope, action.expr, state.clone())
    } else {
        evaluator.enabled_scoped(&action.scope, action.expr, nonstuttering, state.clone())
    };
    let composed = guard.composed();
    let drew = guard.drew();
    let register = guard.host.register.load(Ordering::Relaxed);
    drop(guard);
    if let Err(error) = &result
        && error.class() == dive_eval::ErrorClass::Interrupted
    {
        return Err(EnabledError::Interrupted(error.clone()));
    }
    // The search answers for every value a draw may take only by not drawing:
    // one that reached it through a route no purity test saw decides nothing.
    if drew {
        return Err(EnabledError::Unsupported(ENABLED_DRAW.into()));
    }
    if register {
        return Err(EnabledError::Unsupported(
            crate::REGISTERS_UNSUPPORTED.into(),
        ));
    }
    // A declined composition remains refused even if an inner query or label
    // swallowed its error; accepted bounded composition never sets this flag.
    if composed {
        return Err(EnabledError::Unsupported(
            crate::COMPOSITION_UNSUPPORTED.to_owned(),
        ));
    }
    if model.has_runtime_names() {
        return Err(EnabledError::Unsupported(
            crate::RUNTIME_NAMES_UNSUPPORTED.to_owned(),
        ));
    }
    Ok(result)
}

/// Whether every impure part of `e`, through the definitions it applies, is
/// a `TLCGet("diameter")` read. Conservative: an impurity whose source is
/// not found (an operator parameter, a substituted or constant operator,
/// a `LET` value) counts as another effect.
fn impure_only_by_diameter(ir: &dive_ir::Ir, e: dive_ir::ExprId) -> bool {
    let mut seen = std::collections::HashSet::new();
    diameter_only_in(ir, e, &mut seen)
}

fn diameter_only_in(
    ir: &dive_ir::Ir,
    e: dive_ir::ExprId,
    seen: &mut std::collections::HashSet<dive_ir::DefId>,
) -> bool {
    use dive_ir::{Arg, Expr, OpRef};
    let node = ir.node(e);
    if !node.effects.intersects(dive_ir::Effects::IMPURE) {
        return true;
    }
    let std_of = |callee: &OpRef| match callee {
        OpRef::Std(op) => Some(*op),
        OpRef::Def(d) => ir.def(*d).std,
        _ => None,
    };
    let mut body = None;
    match &node.expr {
        Expr::Apply { callee, args } => {
            if let Some(op) = std_of(callee) {
                if op == StdOp::TlcTLCGet {
                    return matches!(
                        args.as_ref(),
                        [Arg::Expr { expr, .. }]
                            if matches!(&ir.node(*expr).expr, Expr::Str(key) if key.as_ref() == "diameter")
                    );
                }
                if op.impure() {
                    return false;
                }
            } else if let OpRef::Def(d) = callee {
                body = Some(*d);
            } else {
                return false;
            }
            if args.iter().any(|a| matches!(a, Arg::Op { .. })) {
                return false;
            }
        }
        Expr::Def(d) => body = Some(*d),
        Expr::Local(_) | Expr::SubstRef { .. } | Expr::Const(_) | Expr::Unbound(_) => {
            return false;
        }
        _ => {}
    }
    if let Some(d) = body
        && seen.insert(d)
        && !diameter_only_in(ir, ir.def(d).body, seen)
    {
        return false;
    }
    let mut only = true;
    node.expr.for_each_child(|child| {
        if only && !diameter_only_in(ir, child, seen) {
            only = false;
        }
    });
    only
}

/// The reason given when an `ENABLED` search applies a random operator.
const ENABLED_DRAW: &str = "a random draw in ENABLED";

/// Typed source-row query after independent canonical/context admission.
pub(crate) fn source_enabled(
    model: &Model,
    action: &Pred,
    nonstuttering: Option<dive_ir::ExprId>,
    state: &State,
) -> Result<bool, dive_eval::EvalError> {
    model
        .evaluator
        .validate_predicate(&action.scope, action.expr)?;
    if let Some(sub) = nonstuttering {
        model.evaluator.validate_predicate(&action.scope, sub)?;
    }
    let guard = ComposeGuard::install(model);
    let result =
        model
            .evaluator
            .enabled_scoped(&action.scope, action.expr, nonstuttering, state.clone());
    let composed = guard.composed();
    let drew = guard.drew();
    drop(guard);
    if let Err(error) = &result
        && matches!(
            error.class(),
            dive_eval::ErrorClass::Interrupted
                | dive_eval::ErrorClass::ResourceLimit
                | dive_eval::ErrorClass::Bug
        )
    {
        return Err(error.clone());
    }
    if drew {
        return Err(dive_eval::EvalError::unsupported(ENABLED_DRAW));
    }
    if composed {
        return Err(dive_eval::EvalError::unsupported(
            crate::COMPOSITION_UNSUPPORTED,
        ));
    }
    if model.has_runtime_names() {
        return Err(dive_eval::EvalError::unsupported(
            crate::RUNTIME_NAMES_UNSUPPORTED,
        ));
    }
    result
}

/// A private cache domain and bounded composition policy for an ENABLED or
/// lasso evaluation. Existing host grants are forwarded; every declined
/// composition is remembered, including errors swallowed by optional checks.
/// A prior consumer's cached value never substitutes for this replay.
#[derive(Debug)]
struct ComposeGuardHost {
    /// Printing and integer `TLCSet` are allowed and do nothing.
    silent: bool,
    /// A [`Self::silent`] evaluation read a register, or wrote a named one.
    register: AtomicBool,
    inner: Option<Arc<dyn Host>>,
    composition: AtomicBool,
    /// A random operator was applied during the evaluation.
    drew: AtomicBool,
    cache_domain: u64,
}

impl Host for ComposeGuardHost {
    fn java_time(&self) -> Option<u32> {
        self.inner.as_ref().and_then(|h| h.java_time())
    }

    fn check_native_access(&self, op: StdOp) -> Result<(), HostError> {
        self.inner
            .as_ref()
            .map_or(Ok(()), |h| h.check_native_access(op))
    }

    fn print_output(&self, text: &str) -> Result<bool, HostError> {
        let shown = self
            .inner
            .as_ref()
            .map_or(Ok(true), |h| h.print_output(text))?;
        Ok(shown && !self.silent)
    }

    fn check_tlc_access(&self, key: &str, write: bool) -> Result<(), HostError> {
        self.inner
            .as_ref()
            .map_or(Ok(()), |h| h.check_tlc_access(key, write))
    }

    fn random(&self, op: StdOp, args: &[Value], ctx: Ctx) -> Option<Result<Value, HostError>> {
        self.drew.store(true, Ordering::Relaxed);
        self.inner.as_ref().and_then(|h| h.random(op, args, ctx))
    }

    fn random_at(
        &self,
        site: dive_ir::ExprId,
        op: StdOp,
        args: &[Value],
        ctx: Ctx,
    ) -> Option<Result<Value, HostError>> {
        self.drew.store(true, Ordering::Relaxed);
        self.inner
            .as_ref()
            .and_then(|h| h.random_at(site, op, args, ctx))
    }

    fn check_register_write(&self) -> Result<bool, HostError> {
        let stored = self
            .inner
            .as_ref()
            .map_or(Ok(true), |h| h.check_register_write())?;
        Ok(stored && !self.silent)
    }

    fn check_register_access(&self) -> Result<(), HostError> {
        if self.silent {
            self.register.store(true, Ordering::Relaxed);
            return Err(HostError {
                code: 0,
                message: crate::REGISTERS_UNSUPPORTED.to_owned(),
            });
        }
        self.inner
            .as_ref()
            .map_or(Ok(()), |h| h.check_register_access())
    }

    fn check_action_composition(&self) -> Result<(), HostError> {
        self.composition.store(true, Ordering::Relaxed);
        Err(HostError {
            code: 0,
            message: crate::COMPOSITION_UNSUPPORTED.to_owned(),
        })
    }

    fn requires_bounded_action_composition(&self) -> bool {
        true
    }

    fn check_bounded_action_composition(&self) -> Result<(), HostError> {
        let result = self
            .inner
            .as_ref()
            .map_or(Ok(()), |host| host.check_bounded_action_composition());
        if result.is_err() {
            self.composition.store(true, Ordering::Relaxed);
        }
        result
    }

    fn expression_cache_domain(&self) -> u64 {
        self.cache_domain
    }

    fn level(&self) -> Option<i64> {
        self.inner.as_ref().and_then(|h| h.level())
    }

    fn successor_level(&self) -> Result<i64, HostError> {
        self.inner.as_ref().map_or_else(
            || {
                Err(HostError {
                    code: 0,
                    message: dive_eval::PRIMED_LEVEL_UNSUPPORTED.to_owned(),
                })
            },
            |h| h.successor_level(),
        )
    }

    fn counter(&self, counter: Counter) -> Option<i64> {
        self.inner.as_ref().and_then(|h| h.counter(counter))
    }

    fn config(&self) -> Option<RunConfig> {
        self.inner.as_ref().and_then(|h| h.config())
    }

    fn request_exit(&self) -> bool {
        // A side condition of a search is never a checker's exit request.
        false
    }
}

/// Installs a [`ComposeGuardHost`] for one search and restores the host
/// installed before it when dropped.
pub(crate) struct ComposeGuard<'a> {
    model: &'a Model,
    host: Arc<ComposeGuardHost>,
    inner: Option<Arc<dyn Host>>,
}

impl<'a> ComposeGuard<'a> {
    pub(crate) fn install(model: &'a Model) -> Self {
        Self::with_effects(model, false)
    }

    fn with_effects(model: &'a Model, silent: bool) -> Self {
        let inner = model.evaluator.host();
        let cache_domain = inner
            .as_ref()
            .map(|h| h.expression_cache_domain())
            .filter(|domain| *domain != 0)
            .unwrap_or_else(crate::validate::next_cache_domain);
        let host = Arc::new(ComposeGuardHost {
            silent,
            register: AtomicBool::new(false),
            inner: inner.clone(),
            composition: AtomicBool::new(false),
            drew: AtomicBool::new(false),
            cache_domain,
        });
        let _installed_before = model.evaluator.replace_host(Some(host.clone()));
        Self { model, host, inner }
    }

    pub(crate) fn composed(&self) -> bool {
        self.host.composition.load(Ordering::Relaxed)
    }

    /// A random operator was applied while the guard was installed.
    pub(crate) fn drew(&self) -> bool {
        self.host.drew.load(Ordering::Relaxed)
    }
}

impl Drop for ComposeGuard<'_> {
    fn drop(&mut self) {
        let _ = self.model.evaluator.replace_host(self.inner.take());
    }
}
