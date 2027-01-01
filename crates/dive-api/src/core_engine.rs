//! The Core execution engine behind `dive check` (ADR 0117, ADR 0153,
//! `docs/developer/core/`).
//!
//! `dive-model`'s binder builds the model (constants, overrides, split
//! actions and startup values); the core compiles it into a plan and
//! explores it, level by level, on `--workers` threads. Anything the core does not implement is an
//! `unsupported` verdict naming it; there is no other engine to fall back
//! to.

use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;

use dive_core::compile::{ConstBinding, Handoff, Role, RoleArg, RoleSubst};
use dive_eval::{SlotView, St};
use dive_ir::{DefId, ExprId, Ir, LocalRef, Slot};
use dive_runtime::{CheckOptions, CheckResult, Stats, Verdict, Workers};
use dive_value::Value;
use serde_json::{Value as Json, json};

use crate::core_native_graph::{NativeGraph, NativeSink};
use crate::core_native_values::NativeValues;

/// What a core run reports beyond TLC's statistics.
#[derive(Clone, Debug, Default)]
pub(crate) struct CoreRun {
    /// The disabled strategy switches.
    pub(crate) opts: String,
    /// Strategy metrics, as JSON.
    pub(crate) metrics: Json,
    /// Whether the search started: a refusal before it is static, one
    /// during it dynamic.
    pub(crate) searched: bool,
    /// The successor sample (`--core-sample`), as JSON; `Null` without one.
    pub(crate) sample: Json,
    /// Whether the plan reads or writes TLC registers: a counterexample is
    /// then reported only once the independent validator accepts it.
    pub(crate) registers: bool,
    /// Whether the plan writes them: a violation or deadlock without a
    /// counterexample to validate is then refused.
    pub(crate) register_changes: bool,
}

/// What a core run produced: a safety result, or a temporal report.
#[derive(Debug)]
pub(crate) enum CoreOutcome {
    /// A safety result (also a refusal, or the safety ending of a temporal
    /// run).
    Checked(Box<CheckResult>),
    /// A temporal report, finished by `crate::temporal`'s report path.
    Temporal(Box<crate::temporal::Report>),
    /// A real temporal resource stop with actual execution facts.
    TemporalFailure(Box<crate::temporal::Failure>),
}

/// Default completed-level Store reclamation trigger for pure fingerprint
/// safety BFS (ADR 0149). Reclamation is result-preserving; below this measured
/// Store size it never runs, so small and medium searches pay nothing.
pub(crate) const DEFAULT_STORE_COMPACT_BYTES: usize = 256 << 20;

fn unsupported(feature: impl Into<String>) -> Verdict {
    Verdict::Unsupported {
        feature: feature.into(),
    }
}

/// Names the first model feature that distributed safety does not admit.
pub(crate) fn distributed_model_refusal(
    plan: &dive_core::Plan,
    model: &dive_model::Model,
) -> Option<&'static str> {
    Some(if !model.implied_temporals.is_empty() {
        "distributed safety with temporal properties is not implemented"
    } else if plan.symmetry.is_some() {
        "distributed safety with SYMMETRY is not implemented"
    } else if plan.view.is_some() {
        "distributed safety with VIEW is not implemented"
    } else if plan.effects.any {
        "distributed safety with runtime effects (Print, PrintT, RandomElement, TLCGet or TLCSet) is not implemented"
    } else {
        return None;
    })
}

pub(crate) fn result(verdict: Verdict, opts: &CheckOptions, ir: &Ir) -> CheckResult {
    CheckResult {
        symmetry_use: None,
        symmetry_liveness: None,
        seen: None,
        frontier: dive_runtime::FrontierUsage::default(),
        predecessor: dive_runtime::PredecessorUsage::default(),
        verdict,
        error_position: None,
        initial_property_error: None,
        occurrence: None,
        binding_model_error: false,
        stats: None,
        tlc_prints_stats: false,
        counterexample: None,
        diagnostic_witness: None,
        collision: None,
        store: opts.store,
        fp_index: None,
        tlc_fingerprints: false,
        var_names: ir.vars().iter().map(|&d| ir.decl(d).name.clone()).collect(),
        tlc_var_order: ir.tlc_var_order().iter().map(|v| v.index()).collect(),
        output: Vec::new(),
        warnings: Vec::new(),
        notes: Vec::new(),
        workers: Workers {
            requested: opts.workers.max(1),
            // The search sets it; 0 for a run that ends before it.
            used: 0,
            sequential: false,
            reason: None,
        },
        elapsed: std::time::Duration::ZERO,
    }
}

const PASSED_OPERATOR: &str = "a property that passes an operator to one of its operators (core)";

/// Resolves a split slot to a value: chases lazy arguments, evaluating a
/// constant-level one that keeps its value during the search.
fn slot_value(model: &dive_model::Model, view: SlotView) -> Result<Option<Value>, String> {
    match view {
        SlotView::Unset => Ok(None),
        SlotView::Value(v) => Ok(Some(v)),
        SlotView::Lazy(expr, scope) => {
            if let dive_ir::Expr::Local(r) = &model.ir.node(expr).expr {
                let inner = model.evaluator.scope_slot(&scope, *r);
                if !matches!(inner, SlotView::Unset) {
                    return slot_value(model, inner);
                }
            }
            if !model.evaluator.keeps_value(&scope, expr) {
                return Err("a property that passes an expression with TLCGet, a random value or another effect to one of its operators (core)".into());
            }
            model
                .evaluator
                .eval_scoped(&scope, expr, &St::constant())
                .map(Some)
                .map_err(|e| {
                    format!("a property with a state or action passed to an operator that Core cannot bind there: {e}")
                })
        }
        _ => Err(PASSED_OPERATOR.into()),
    }
}

pub(crate) fn role(
    model: &dive_model::Model,
    name: String,
    expr: ExprId,
    scope: &dive_eval::Scope,
) -> Result<Role, String> {
    let mut substs = role_substs(model, &name, scope)?;
    let def = scope.def();
    let slots = split_slots(model, scope, def, 0, &mut substs)?;
    // A `LET` operator or `LAMBDA` that splitting inlined runs in its own
    // frame inside the frames of its lexical parents; their split slots come
    // along, outermost first.
    let mut outer = Vec::new();
    let mut inner = def;
    let mut up = 0;
    while let dive_ir::DefScope::Local { parent } | dive_ir::DefScope::Inline { parent } =
        model.ir.def(inner).scope
    {
        up += 1;
        outer.push((parent, split_slots(model, scope, parent, up, &mut substs)?));
        inner = parent;
    }
    outer.reverse();
    Ok(Role {
        name,
        expr,
        def,
        slots,
        outer,
        substs,
    })
}

/// The slots splitting bound in the frame of `def`, `up` frames out of
/// `scope`.
fn split_slots(
    model: &dive_model::Model,
    scope: &dive_eval::Scope,
    def: dive_ir::DefId,
    up: u32,
    substs: &mut Vec<RoleSubst>,
) -> Result<Vec<(Slot, Value)>, String> {
    let n = model.ir.def(def).frame.len();
    let mut slots = Vec::new();
    for i in 0..n {
        #[allow(clippy::cast_possible_truncation, reason = "frames are small")]
        let slot = Slot(i as u32);
        // The core binds `LET` values itself, lazily (`bind_role_lets`).
        if is_let_slot(model, def, slot) {
            continue;
        }
        let local = LocalRef { up, slot };
        let view = model.evaluator.scope_slot(scope, local);
        if matches!(view, SlotView::Other)
            && model
                .ir
                .def(def)
                .params
                .get(i)
                .is_some_and(|param| param.arity == 2)
            && let Some(op) = model
                .evaluator
                .split_comparison(scope, local)
                .map_err(|e| e.to_string())?
        {
            substs.push(RoleSubst::Comparison { def, slot, op });
            continue;
        }
        if let Some(value) = argument(model, &view, scope, 0)? {
            substs.push(RoleSubst::Argument { def, slot, value });
            continue;
        }
        if let Some(v) = slot_value(model, view)? {
            slots.push((slot, v));
        }
    }
    Ok(slots)
}

/// The state or action that a slot holds, or `None` for a constant and for
/// what [`slot_value`] refuses. Its frame has the substitutions of `role`, or
/// those of instances around it: the ones `role` adds replace declarations
/// that such a frame cannot name.
fn argument(
    model: &dive_model::Model,
    view: &SlotView,
    role: &dive_eval::Scope,
    depth: u32,
) -> Result<Option<RoleArg>, String> {
    let SlotView::Lazy(expr, scope) = view else {
        return Ok(None);
    };
    let node = model.ir.node(*expr);
    if depth > 64 {
        return Ok(None);
    }
    // An `INSTANCE` passes its own parameter on: what counts is the frame of
    // the argument it stands for.
    if let dive_ir::Expr::Local(r) = &node.expr {
        let inner = model.evaluator.scope_slot(scope, *r);
        if !matches!(inner, SlotView::Unset) {
            return argument(model, &inner, role, depth + 1);
        }
    }
    let changes = model.evaluator.changes_after_startup(*expr);
    if !scope.encloses_substitutions(role) || changes.intersects(dive_ir::Effects::IMPURE) {
        return Ok(None);
    }
    let value = written_in(model, *expr, scope, role, depth)?;
    // An expression over a parameter may have the level of a constant, as may
    // one that reads `TLCGet("level")`.
    if node.level == dive_ir::Level::Constant
        && value.args.is_empty()
        && changes == dive_ir::Effects::NONE
    {
        // An operator parameter hides the level of what it stands for.
        let hidden = value
            .others
            .iter()
            .any(|(_, view)| matches!(view, SlotView::Other));
        if hidden
            && model
                .evaluator
                .eval_scoped(scope, *expr, &St::constant())
                .is_err()
        {
            return Err(PASSED_OPERATOR.into());
        }
        return Ok(None);
    }
    value.bound(model).map(Some)
}

/// An expression with what the frame it was written in holds.
struct Written {
    expr: ExprId,
    def: dive_ir::DefId,
    args: Vec<(Slot, RoleArg)>,
    /// The slots that hold no state or action.
    others: Vec<(Slot, SlotView)>,
}

impl Written {
    fn bound(self, model: &dive_model::Model) -> Result<RoleArg, String> {
        let mut slots = Vec::new();
        for (slot, view) in self.others {
            if let Some(value) = slot_value(model, view)? {
                slots.push((slot, value));
            }
        }
        Ok(RoleArg {
            expr: self.expr,
            def: self.def,
            slots,
            args: self.args,
        })
    }
}

/// `expr`, written in the frame of `scope`.
fn written_in(
    model: &dive_model::Model,
    expr: ExprId,
    scope: &dive_eval::Scope,
    role: &dive_eval::Scope,
    depth: u32,
) -> Result<Written, String> {
    let def = scope.def();
    let (mut others, mut args) = (Vec::new(), Vec::new());
    for i in 0..model.ir.def(def).frame.len() {
        #[allow(clippy::cast_possible_truncation, reason = "frames are small")]
        let slot = Slot(i as u32);
        // The core binds `LET` values itself, lazily (`bind_role_lets`).
        if is_let_slot(model, def, slot) {
            continue;
        }
        let view = model.evaluator.scope_slot(scope, LocalRef { up: 0, slot });
        match argument(model, &view, role, depth + 1)? {
            Some(value) => args.push((slot, value)),
            None => others.push((slot, view)),
        }
    }
    Ok(Written {
        expr,
        def,
        args,
        others,
    })
}

/// Whether a frame slot holds a `LET` value.
fn is_let_slot(model: &dive_model::Model, def: dive_ir::DefId, slot: Slot) -> bool {
    model
        .ir
        .def(def)
        .frame
        .get(slot.index())
        .is_some_and(|s| matches!(s.kind, dive_ir::SlotKind::LetValue(_)))
}

/// The `INSTANCE` substitutions active at a split role (splitting entered
/// an instantiated definition), outermost first. A passed operator keeps its
/// identity, and a `LAMBDA` the bound slots of the frame it was written in. An
/// expression is evaluated under the substitutions of the instances around its
/// own. Nested instances of which one receives an operator, or that replace a
/// declaration again, remain named refusals.
fn role_substs(
    model: &dive_model::Model,
    name: &str,
    scope: &dive_eval::Scope,
) -> Result<Vec<RoleSubst>, String> {
    if !scope.has_substitutions() {
        return Ok(Vec::new());
    }
    let nested = || {
        Err(format!(
            "the split action {name} inside nested INSTANCE substitutions (M1 core)"
        ))
    };
    let mut out = Vec::new();
    let decls = scope.substituted();
    // How many of `out` stand for the first `n` substitutions.
    let mut before = Vec::with_capacity(decls.len());
    let mut deepest = 0;
    for (i, &decl) in decls.iter().enumerate() {
        before.push(out.len());
        if decls[..i].contains(&decl) {
            return nested();
        }
        match model.evaluator.scope_subst_slot(scope, decl) {
            SlotView::Unset => {}
            SlotView::Value(value) => out.push(RoleSubst::Value { decl, value }),
            SlotView::Lazy(expr, s) if s.encloses_substitutions(scope) => {
                let around = s.substituted().len();
                let Some(&outer) = before.get(around) else {
                    return nested();
                };
                deepest = deepest.max(around);
                out.push(RoleSubst::Expr {
                    decl,
                    value: written_in(model, expr, &s, &s, 0)?.bound(model)?,
                    outer,
                });
            }
            SlotView::Other => {
                let Some((op, written)) = model
                    .evaluator
                    .scope_passed_operator(scope, decl)
                    .map_err(|error| error.to_string())?
                else {
                    return Err(format!(
                        "the split action {name} with an opaque operator substitution (core)"
                    ));
                };
                let frame = match (&op, written) {
                    (dive_ir::OpRef::Def(d), Some(s)) => {
                        let body = model.ir.def(*d).body;
                        Some(written_in(model, body, &s, scope, 0)?.bound(model)?)
                    }
                    _ => None,
                };
                out.push(RoleSubst::Operator { decl, op, frame });
            }
            _ => return nested(),
        }
    }
    if deepest > 0
        && out
            .iter()
            .any(|entry| matches!(entry, RoleSubst::Operator { .. }))
    {
        return nested();
    }
    Ok(out)
}

fn named_roles(
    model: &dive_model::Model,
    named: &[dive_model::Named],
) -> Result<Vec<Role>, String> {
    named
        .iter()
        .map(|n| role(model, n.name.clone(), n.pred.expr, &n.pred.scope))
        .collect()
}

/// An action with constant parameters can tail-call itself before making
/// its first assignment. Follow the selected IF arms in the split scope:
/// the terminal arm still has to *generate* successors, whereas compiling
/// that call as a Boolean would read an unassigned primed variable.
fn split_tail(
    model: &dive_model::Model,
    expr: ExprId,
    scope: &dive_eval::Scope,
) -> Option<(ExprId, dive_eval::Scope)> {
    use dive_ir::{Arg, DefScope, Expr, Level, OpRef};

    let id = scope.def();
    let def = model.ir.def(id);
    let ev = &model.evaluator;
    if def.body != expr
        || def.scope != DefScope::TopLevel
        || scope.has_substitutions()
        || def.level != Level::Action
        || def.params.len() != 1
        || ev.is_value_override(id)
    {
        return None;
    }
    let Expr::If { cond, then, other } = model.ir.node(expr).expr else {
        return None;
    };
    let tail = |arm| {
        let Expr::Apply {
            callee: OpRef::Def(d),
            args,
        } = &model.ir.node(arm).expr
        else {
            return None;
        };
        let [Arg::Expr { expr, .. }] = &args[..] else {
            return None;
        };
        (ev.redirected(*d) == id && !ev.is_value_override(*d)).then_some(*expr)
    };
    let (argument, done, terminal) = match (tail(then), tail(other)) {
        (None, Some(arg)) => (arg, true, then),
        (Some(arg), None) => (arg, false, other),
        _ => return None,
    };
    // Only specialize an integer loop over the split argument. Don't
    // speculate on state reads or force a set, thunk or effect at startup.
    if !matches!(ev.scope_params(scope, id).as_slice(), [Some(Value::Int(_))])
        || ![cond, argument].into_iter().all(|e| {
            model.ir.node(e).level == Level::Constant
                && split_scalar(&model.ir, e)
                && !ev.impure_after_startup_in(e, scope)
        })
    {
        return None;
    }
    let mut current = scope.clone();
    // Keep the original role if the loop fails or exceeds Core's call
    // depth. No prefix of a recursion is a complete action.
    for _ in 0..64 {
        let eval = |e| ev.eval_scoped(&current, e, &St::constant()).ok();
        let Value::Bool(is_done) = eval(cond)? else {
            return None;
        };
        if is_done == done {
            return Some((terminal, current));
        }
        let value @ Value::Int(_) = eval(argument)? else {
            return None;
        };
        current = ev.scope_bind(&current, Slot(0), value).ok()?;
    }
    None
}

/// Only direct scalar operations on the integer parameter and literals.
/// Evaluation itself stays with the binder, including arithmetic errors.
fn split_scalar(ir: &Ir, expr: ExprId) -> bool {
    use dive_ir::{Arg, BuiltinOp, Expr, OpRef, StdOp};
    let scalar = |e| {
        matches!(
            ir.node(e).expr,
            Expr::Local(LocalRef {
                up: 0,
                slot: Slot(0)
            }) | Expr::Num(_)
        )
    };
    match &ir.node(expr).expr {
        Expr::Builtin {
            op: BuiltinOp::Eq | BuiltinOp::Neq,
            args,
        } => args.iter().copied().all(scalar),
        Expr::Apply {
            callee:
                OpRef::Std(
                    StdOp::NaturalsPlus
                    | StdOp::IntegersPlus
                    | StdOp::NaturalsMinus
                    | StdOp::IntegersMinus
                    | StdOp::NaturalsLt
                    | StdOp::IntegersLt
                    | StdOp::NaturalsGt
                    | StdOp::IntegersGt
                    | StdOp::NaturalsLeq
                    | StdOp::IntegersLeq
                    | StdOp::NaturalsGeq
                    | StdOp::IntegersGeq,
                ),
            args,
        } => args
            .iter()
            .all(|a| matches!(a, Arg::Expr { expr, .. } if scalar(*expr))),
        _ => scalar(expr),
    }
}

fn action_roles(
    model: &dive_model::Model,
    actions: &[dive_eval::next::Action],
) -> Result<Vec<Role>, String> {
    actions
        .iter()
        .map(|a| {
            let (expr, scope) = a.compilation_predicate();
            let (expr, scope) = split_tail(model, expr, &scope).unwrap_or((expr, scope));
            role(model, a.label().to_owned(), expr, &scope)
        })
        .collect()
}

/// The composition mode Core runs for a requested one: Core implements
/// only the TLA+ meaning of `A \cdot B`, so a request for TLC's accounting
/// (`--action-composition=tlc`) runs that meaning, a documented gap (D-022).
pub(crate) fn core_composition(mode: dive_eval::ActionComposition) -> dive_eval::ActionComposition {
    match mode {
        dive_eval::ActionComposition::Tlc => dive_eval::ActionComposition::Tla,
        other => other,
    }
}

/// Refuses what M0 does not model, before any work.
/// A run option the core does not implement, which would change the
/// result if the core ignored it.
pub(crate) fn option_refusal(options: &CheckOptions, profile_tlc: bool) -> Option<String> {
    let e = &options.eval;
    let refused = if options.tlc_fingerprints && !profile_tlc {
        "TLC fingerprints outside --compat=tlc"
    } else if e.max_depth != dive_eval::Options::dive().max_depth {
        "an evaluation depth other than the default"
    } else if e.action_composition != dive_eval::Options::dive().action_composition
        && e.action_composition != dive_eval::Options::tlc().action_composition
    {
        "--action-composition=tlc"
    } else if options.chaos.is_some() {
        "--chaos"
    } else {
        return None;
    };
    Some(format!("{refused} under the core engine"))
}

fn refusal(model: &dive_model::Model, temporal: bool) -> Option<String> {
    // The liveness route checks the temporal properties the binder lists,
    // and refuses its SYMMETRY in `symmetry_refusal`.
    if let Some(u) = model.unsupported.iter().find(|u| {
        !(temporal
            && matches!(
                u.kind,
                dive_model::UnsupportedKind::TemporalProperty
                    | dive_model::UnsupportedKind::Symmetry
            ))
    }) {
        return Some(u.feature.clone());
    }
    // Implied initial predicates and actions run on the core; a genuine
    // temporal property needs `dive-liveness`, on the liveness route.
    if !temporal && !model.implied_temporals.is_empty() {
        return Some("temporal properties (M0 core engine)".into());
    }
    if model
        .postconditions
        .as_ref()
        .map_or(true, |p| !p.is_empty())
    {
        return Some("POSTCONDITION (M0 core engine)".into());
    }
    None
}

/// The SYMMETRY refusal of a temporal model. It comes after TLC's start-up
/// formula errors (2213, 2214), which TLC reports before it builds any
/// symmetry.
fn symmetry_refusal(model: &dive_model::Model, temporal: bool) -> Option<String> {
    if temporal
        && let Some(u) = model
            .unsupported
            .iter()
            .find(|u| matches!(u.kind, dive_model::UnsupportedKind::Symmetry))
    {
        return Some(u.feature.clone());
    }
    // With genuine temporal properties, the default policy (D-005) checks
    // the whole run unreduced: the start-up prepares no symmetry maps, and
    // the report names the policy. Other policies are refused by the binder.
    if model.symmetry.is_some()
        && !model.implied_temporals.is_empty()
        && !(temporal && model.unreduced_symmetry_liveness())
    {
        return Some("SYMMETRY (M0 core engine)".into());
    }
    None
}

/// The binder's start-up evaluation of a constant definition it left to the
/// core: `Evaluator::precompute`, as `processConstantDefns` runs it. A
/// failure leaves no value, as the binder swallows it.
#[derive(Debug)]
struct BinderStartup(dive_eval::Evaluator);

impl dive_core::compile::StartupEvaluator for BinderStartup {
    fn evaluate(&self, def: DefId) -> Option<dive_value::Value> {
        let value = self.0.precompute(def).ok().flatten()?;
        Some(crate::core_record_types::compact(&value, &self.0).unwrap_or(value))
    }
}

/// The evaluator that validates counterexamples also decides which constant
/// parts have a value, so that both sides get one answer.
#[derive(Debug)]
struct EvaluatorParts(dive_eval::Evaluator);

impl dive_core::certain::ConstantParts for EvaluatorParts {
    fn constant_part(&self, e: ExprId) -> dive_ir::certain::Constant {
        self.0.constant_part(e)
    }
}

pub(crate) fn handoff<'a>(
    model: &'a dive_model::Model,
    ir: &'a Ir,
    symmetry: Vec<Vec<(String, String)>>,
) -> Result<Handoff<'a>, String> {
    let ev = &model.evaluator;
    let constants = (0..ir.consts().len())
        .map(|i| {
            #[allow(clippy::cast_possible_truncation, reason = "dense ids")]
            let c = dive_ir::ConstId(i as u32);
            ev.constant_binding(c).map(|b| match b {
                dive_eval::ConstBinding::Value(v) => ConstBinding::Value(v),
                dive_eval::ConstBinding::Def(d) => ConstBinding::Def(d),
            })
        })
        .collect();
    let mut redirects = HashMap::new();
    let mut std_redirects = HashMap::new();
    let mut precomputed = HashMap::new();
    let mut overrides = std::collections::HashSet::new();
    for (i, def) in ir.defs().iter().enumerate() {
        #[allow(clippy::cast_possible_truncation, reason = "dense ids")]
        let d = DefId(i as u32);
        let r = ev.redirected(d);
        if r != d {
            redirects.insert(d, r);
            if let Some(op) = def.std
                && ir.reaches_std_uses(d)
            {
                std_redirects.insert(op, r);
            }
        }
        if let Some(v) = ev.precomputed(d) {
            if ev.is_value_override(d) {
                overrides.insert(d);
            }
            precomputed.insert(d, v);
        } else if let Some(v) = ev.value_override(d) {
            // `Op = v` for a definition the binder did not precompute (for
            // example `NoVal = NoVal`, a model value).
            overrides.insert(d);
            precomputed.insert(d, v);
        }
        // `Nat = {0, 1}`: uses of a Java-implemented definition reach it
        // through its `StdOp`, which now leads to the configured value (#1707).
        if let Some(op) = def.std
            && r == d
            && overrides.contains(&d)
            && ir.reaches_std_uses(d)
        {
            std_redirects.insert(op, d);
        }
    }
    // A use by `StdOp` means the definition the root module sees. A
    // module-scoped entry on an `INSTANCE` copy of it must not take its place.
    for (name, symbol) in &ir.module(ir.root()).context {
        if let dive_ir::Symbol::Def(d) = symbol
            && !name.contains('!')
            && ir.reaches_std_uses(*d)
            && let Some(op) = ir.def(*d).std
        {
            if let Some(&target) = redirects.get(d) {
                std_redirects.insert(op, target);
            } else if overrides.contains(d) {
                std_redirects.insert(op, *d);
            }
        }
    }
    Ok(Handoff {
        ir,
        ctx: ev.options().ctx,
        action_composition: ev.options().action_composition == dive_eval::ActionComposition::Tla,
        java_time: ev.java_time(),
        constants,
        redirects,
        std_redirects,
        precomputed,
        overrides,
        deferred: model.deferred_constants.clone(),
        unevaluated: model.unevaluated_constants.clone(),
        startup_evaluator: (!model.deferred_constants.is_empty()).then(|| {
            Arc::new(BinderStartup(model.evaluator.clone()))
                as Arc<dyn dive_core::compile::StartupEvaluator>
        }),
        startup_control: None,
        // Its expressions are those of the evaluator's own IR.
        constant_parts: std::ptr::eq(ir, model.evaluator.ir().as_ref()).then(|| {
            Arc::new(EvaluatorParts(model.evaluator.clone()))
                as Arc<dyn dive_core::certain::ConstantParts>
        }),
        assumptions: model.deferred_assumptions.clone(),
        init: action_roles(model, &model.init_actions)?,
        next: action_roles(model, &model.actions)?,
        invariants: named_roles(model, &model.invariants)?,
        constraints: named_roles(model, &model.constraints)?,
        action_constraints: named_roles(model, &model.action_constraints)?,
        implied_inits: named_roles(model, &model.implied_inits)?,
        implied_actions: named_roles(model, &model.implied_actions)?,
        check_deadlock: model.settings.check_deadlock,
        symmetry,
        view: model
            .view
            .as_ref()
            .map(|n| role(model, n.name.clone(), n.pred.expr, &n.pred.scope))
            .transpose()?,
    })
}

/// The note on a stop in the default profile: the same text as
/// `dive_runtime::note_canonical_stop`'s, kept in step by hand. The
/// report-schema fixtures in `crates/dive-cli/tests/fixtures/report-schema/`
/// pin this copy, which is the one Core reports.
const CANONICAL_STOP_NOTE: &str = "The default profile explores sets in canonical order. When several violations are reachable at the same depth, which one is reported, and the counts at the stop, may differ under --compat=tlc; dive does not yet detect whether the order mattered in this run.";

/// The core's value semantics for the run's evaluation options: each of
/// `--compat=tlc`'s components maps to its own switch.
pub(crate) fn semantics(eval: &dive_eval::Options) -> dive_core::Semantics {
    dive_core::Semantics {
        string_order: if eval.ctx.order == dive_value::ValueOrder::Tlc {
            dive_core::strings::StringOrder::Token
        } else {
            dive_core::strings::StringOrder::Text
        },
        int_mode: match eval.ctx.int_mode {
            dive_value::IntMode::Tlc => dive_core::int::IntMode::Tlc,
            dive_value::IntMode::Big => dive_core::int::IntMode::Big,
        },
        tlc_comparisons: eval.comparisons == dive_eval::Comparisons::Tlc,
        tlc_exploration: eval.exploration == dive_eval::ExplorationOrder::Tlc,
        free_primes: eval.free_primes == dive_eval::FreePrimes::Decide,
        hidden_queries: if eval.is_tlc() {
            dive_core::store::HiddenQueries::IdentityOnly
        } else {
            dive_core::store::HiddenQueries::Fresh
        },
        except_at: if eval.tlc_except_at {
            dive_core::store::ExceptAtBinding::Caller
        } else {
            dive_core::store::ExceptAtBinding::Lexical
        },
    }
}

/// A store with the run's semantics. Under TLC's string order its table is
/// first fed the binder's start-up names, in TLC's encounter
/// order, and then sealed: a name TLC meets later gets a token that depends
/// on evaluation order, which the core refuses rather than guess.
pub(crate) fn store_for(
    model: &dive_model::Model,
    hashcons: bool,
    semantics: dive_core::Semantics,
) -> Result<dive_core::Store, String> {
    let store = dive_core::Store::with_semantics(hashcons, semantics);
    store.set_printer(dive_core::print::Printer {
        names: Arc::clone(&model.names),
        ctx: model.evaluator.options().ctx,
    });
    if semantics.string_order == dive_core::strings::StringOrder::Token {
        let n = model.evaluator.startup_names();
        let mut texts = Vec::with_capacity(n);
        for tok in 0..n {
            let atom = u32::try_from(tok)
                .ok()
                .and_then(|t| model.names.resolve(t))
                .ok_or_else(|| format!("start-up name {tok} is missing from the name table"))?;
            texts.push(atom);
        }
        store
            .strings()
            .preload(texts.iter().map(dive_value::Atom::as_str))
            .map_err(|e| e.to_string())?;
        store.strings().seal();
    }
    Ok(store)
}

/// A model that fails to bind ends the run before any search (for example
/// TLC's `TLC_INTEGER_TOO_BIG` for a numeral outside 32 bits under
/// `--compat=tlc`). The core binds with the run's own host and binding
/// options, so its failure is the run's result: the verdict, what the binder
/// printed before it and its warnings, in the form every engine reports a
/// binding failure (`dive_runtime::bare`).
///
/// In the default profile the core's binder leaves some pure constant
/// definitions unevaluated (`dive_model::bind_deferring_constants`). That
/// cannot change a binding failure: TLC swallows the failure of a start-up
/// evaluation, and a pure definition prints nothing and draws nothing, so
/// the failing stage, its error and the output before it are those of the
/// full binding.
fn binding_failure(
    ir: &Arc<Ir>,
    options: &CheckOptions,
    failure: &dive_model::Failure,
) -> CheckResult {
    let mut r = dive_runtime::bare(Verdict::from(&failure.error), options, ir);
    r.binding_model_error = matches!(r.verdict, Verdict::ModelError { .. });
    dive_runtime::messages(&failure.output, &mut r);
    r
}

/// Why start-up did not evaluate the constant invariant `invariant`, when the
/// size of a set was the reason ([`dive_model::Model::oversized_constants`]).
fn oversized_invariant<'a>(
    ir: &Ir,
    model: &'a dive_model::Model,
    invariant: &dive_model::Named,
) -> Option<&'a str> {
    model
        .oversized_constants
        .iter()
        .find(|&(&d, _)| ir.def(d).body == invariant.pred.expr)
        .map(|(_, refusal)| refusal.as_str())
}

/// The result of a `FALSE` constant invariant, as the binder reports one it
/// evaluates. The search can find its value without the set that start-up
/// could not build, so the report does not depend on the memory limit.
fn false_constant_invariant(
    name: &str,
    options: &CheckOptions,
    ir: &Arc<Ir>,
    output: &[dive_model::Message],
) -> CheckResult {
    let error = dive_model::BindError::tlc(
        dive_model::Ec::TlcConfigIdHasValue,
        &["invariant", name, "FALSE"],
    );
    let mut r = dive_runtime::bare(Verdict::from(&error), options, ir);
    r.binding_model_error = true;
    dive_runtime::messages(output, &mut r);
    r
}

/// `SYMMETRY`, prepared by `dive-model`'s binder: its maps by
/// model-value name (none when it is not applied), its start-up warnings and
/// what the report says of it.
#[derive(Clone, Default)]
struct Symmetry {
    maps: Vec<Vec<(String, String)>>,
    warnings: Vec<(u32, String)>,
    used: Option<dive_runtime::SymmetryUse>,
}

impl Symmetry {
    /// Moves the warnings and the outcome into a report.
    fn report(&mut self, r: &mut CheckResult) {
        r.warnings.append(&mut self.warnings);
        r.symmetry_use = self.used.take();
        if let Some(dive_runtime::SymmetryUse {
            declared,
            unreduced: Some(reason),
        }) = &r.symmetry_use
        {
            r.notes.push(format!(
                "SYMMETRY {declared} is not applied: {reason}. Every state is searched and counted without it, so that no violation is lost (D-016)."
            ));
        }
    }
}

/// Why `symmetry` ended the run before the search.
enum SymmetryEnd {
    Refused(String),
    Model(Verdict),
}

impl SymmetryEnd {
    fn into_result(self, options: &CheckOptions, ir: &Ir) -> CheckResult {
        match self {
            Self::Refused(feature) => result(unsupported(feature), options, ir),
            Self::Model(v) => {
                let mut r = result(v, options, ir);
                r.binding_model_error = matches!(r.verdict, Verdict::ModelError { .. });
                r
            }
        }
    }
}

/// The symmetry group's bounds for a run with `memory` bytes, or the
/// machine's memory when the run has no memory budget.
pub(crate) fn symmetry_limits(memory: Option<u64>) -> dive_model::symmetry::Limits {
    dive_model::symmetry::Limits::for_memory(memory.or_else(dive_runtime::budget::physical_bytes))
}

fn symmetry(
    model: &mut dive_model::Model,
    config: &dive_config::ModelConfig,
    profile_tlc: bool,
    memory: Option<u64>,
    unreduced: Option<&str>,
) -> Result<Symmetry, SymmetryEnd> {
    let prepared = model
        .prepare_symmetry(
            config,
            dive_model::symmetry::Mode::Checked,
            symmetry_limits(memory),
        )
        .map_err(|e| SymmetryEnd::Model(Verdict::from(&e)))?;
    let mut out = Symmetry::default();
    let Some(prepared) = prepared else {
        return Ok(out);
    };
    for w in &prepared.warnings {
        match w {
            dive_model::Message::Warning { code, message } => {
                out.warnings.push((code.code(), message.clone()));
            }
            dive_model::Message::Print(_) => {
                return Err(SymmetryEnd::Refused(
                    "printed output while preparing SYMMETRY (core)".into(),
                ));
            }
        }
    }
    let declared = model.symmetry.clone().unwrap_or_default();
    let feature = format!("SYMMETRY {declared}");
    model.unsupported.retain(|u| u.feature != feature);
    if let Some(reduction) = &prepared.reduction
        && !reduction.maps().is_empty()
    {
        // The default profile applies a reduction only to a model shown to
        // stay the same under its permutations (D-016). `--compat=tlc`
        // applies it to any model, as TLC does.
        let reason = match unreduced {
            Some(reason) => Some(reason.to_owned()),
            None if profile_tlc => None,
            None => model.symmetry_dependence(reduction),
        };
        let applied = reason.is_none();
        out.used = Some(dive_runtime::SymmetryUse {
            declared,
            unreduced: reason,
        });
        if !applied {
            return Ok(out);
        }
        let universe = reduction.universe();
        for map in reduction.maps() {
            let mut pairs = Vec::new();
            for (from, &to) in map.images().iter().enumerate() {
                if from != to {
                    let (Some(a), Some(b)) = (universe.get(from), universe.get(to)) else {
                        return Err(SymmetryEnd::Refused(
                            "a SYMMETRY map outside its universe (core)".into(),
                        ));
                    };
                    pairs.push((a.as_str().to_owned(), b.as_str().to_owned()));
                }
            }
            out.maps.push(pairs);
        }
    }
    Ok(out)
}

/// Gives the store the run's random streams: the startup stream where the
/// binder left it, and states keyed by `dive-store`'s TLC fingerprinter.
fn arm_draws(
    store: &dive_core::Store,
    host: &dive_stdlib::host::RunHost,
    ir: &Ir,
    options: &CheckOptions,
) -> Result<(), String> {
    let streams = host.streams();
    let startup = host.stream();
    let tlc_order: Vec<usize> = ir.tlc_var_order().iter().map(|v| v.index()).collect();
    let seeder = dive_store::state::StateFingerprinter::tlc(options.fp_index, &tlc_order)
        .ok_or_else(|| {
            format!(
                "fingerprint polynomial index {} out of range",
                options.fp_index
            )
        })?;
    let Some(printer) = store.printer() else {
        return Err("RandomElement without the model's names (core)".into());
    };
    store.set_draws(Arc::new(crate::core_random::CoreDraws {
        streams,
        startup,
        startup_drew: startup != streams.startup(),
        seeder,
        names: Arc::clone(&printer.names),
        ctx: printer.ctx,
    }));
    Ok(())
}

/// A model compiled for the core: what `check` explores.
pub(crate) struct Prepared {
    pub(crate) model: dive_model::Model,
    pub(crate) host: Arc<dive_stdlib::host::RunHost>,
    pub(crate) start: Startup,
    pub(crate) store: Arc<dive_core::Store>,
    pub(crate) plan: dive_core::Plan,
    pub(crate) compile_time: std::time::Duration,
    /// The run's stop interrupted an `ASSUME`, so it is not known to hold.
    /// [`startup_stop`] then stops the run.
    pub(crate) assumption_interrupted: bool,
}

/// The byte cap of each worker's memo tables: a sixty-fourth of the run's
/// memory ceiling, shared by the workers, between 1 MiB and
/// [`dive_core::memo::DEFAULT_CAP`] (`06-memoization.md` §6). The cap only
/// bounds a cache, so it never changes a result.
pub(crate) fn memo_cap(ceiling: Option<u64>, workers: usize) -> usize {
    let most = dive_core::memo::DEFAULT_CAP;
    ceiling.map_or(most, |bytes| {
        let share = bytes / 64 / u64::try_from(workers).unwrap_or(u64::MAX).max(1);
        usize::try_from(share).unwrap_or(most).clamp(1 << 20, most)
    })
}

/// Binds, checks the ASSUMEs and compiles the plan, as `check` does before
/// its search; `temporal` admits genuine temporal properties (the liveness
/// route). The `Err` is the run's result.
#[allow(
    clippy::too_many_lines,
    reason = "the start-up stages of a core run, in order"
)]
pub(crate) fn prepare(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    profile_tlc: bool,
    core_opts: dive_core::Opts,
    temporal: bool,
) -> Result<Prepared, Box<CheckResult>> {
    let prepared = prepare_observed(
        ir,
        config,
        options,
        profile_tlc,
        core_opts,
        temporal,
        None,
        None,
    )
    .map_err(|early| match early {
        Early::Result(r) => r,
        Early::Stopped(stop) => Box::new(stop.into_result(options, ir)),
        Early::StartupTautology { .. } => Box::new(result(
            unsupported(crate::core_temporal::STARTUP_TAUTOLOGY),
            options,
            ir,
        )),
    })?;
    if prepared.assumption_interrupted
        && let Some(verdict) = startup_stop(options)
    {
        return Err(Box::new(result(verdict, options, ir)));
    }
    Ok(prepared)
}

/// The run's stop while the binder evaluated: there is no model.
pub(crate) struct BindingStop {
    verdict: Verdict,
    /// The binder's output before the stop.
    output: Vec<dive_model::Message>,
    /// The symmetry policy of the temporal properties, when there are any.
    temporal: Option<dive_model::SymmetryLivenessResolution>,
}

impl BindingStop {
    fn into_result(self, options: &CheckOptions, ir: &Ir) -> CheckResult {
        let mut r = result(self.verdict, options, ir);
        dive_runtime::messages(&self.output, &mut r);
        r
    }

    /// The report of the stop, or of a refusal that holds at any budget.
    fn into_outcome(
        self,
        options: &CheckOptions,
        ir: &Ir,
        started: Instant,
        route: Option<crate::core_temporal::Route>,
    ) -> CoreOutcome {
        let refusal = self
            .temporal
            .is_some()
            .then(|| temporal_storage_refusal(options))
            .flatten();
        let mut r = match (refusal, self.temporal) {
            (Some(feature), _) => result(unsupported(feature), options, ir),
            (None, Some(symmetry)) => {
                return CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_startup_stop(
                    self.verdict,
                    started,
                    route_checks(route),
                    symmetry,
                    self.output,
                )));
            }
            (None, None) => Self {
                temporal: None,
                ..self
            }
            .into_result(options, ir),
        };
        r.elapsed = started.elapsed();
        CoreOutcome::Checked(Box::new(r))
    }
}

/// The periodic checks a temporal route reports.
fn route_checks(
    route: Option<crate::core_temporal::Route>,
) -> Option<dive_liveness::analyze::periodic::Checks> {
    route.flatten().map(
        |(schedule, _, _)| dive_liveness::analyze::periodic::Checks {
            schedule,
            ..Default::default()
        },
    )
}

/// The storage options a check with temporal properties refuses.
fn temporal_storage_refusal(options: &CheckOptions) -> Option<&'static str> {
    if options.store_compact_bytes.is_some() || options.independent_frontier {
        return Some("Store reclamation with runtime effects or native temporal capture");
    }
    (options.frontier_memory_bytes.is_some()
        || options.frontier_directory.is_some()
        || options.candidate_memory_bytes.is_some()
        || options.candidate_directory.is_some()
        || options.predecessor_memory_bytes.is_some()
        || options.predecessor_directory.is_some())
    .then_some("spilled or reclaimed native temporal storage under the core engine")
}

/// Why start-up ended before the search.
pub(crate) enum Early {
    /// The run's result: a refusal, a binding error, a false or failing
    /// ASSUME, or a start-up stop.
    Result(Box<CheckResult>),
    /// The run's stop interrupted the binder.
    Stopped(Box<BindingStop>),
    /// TLC's start-up tautology (2253): the normalization of the temporal
    /// properties has no solutions, decided before any ASSUME.
    StartupTautology {
        /// The binder's output.
        output: Vec<dive_model::Message>,
        /// The bound model's symmetry resolution for the report, absent
        /// when the binder found the tautology.
        symmetry_liveness: Option<dive_model::SymmetryLivenessResolution>,
    },
}

fn early(r: CheckResult) -> Early {
    Early::Result(Box::new(r))
}

#[allow(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "existing ordered startup and compilation with explicit producer-only observation"
)]
fn prepare_observed(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    profile_tlc: bool,
    core_opts: dive_core::Opts,
    temporal: bool,
    debugger: Option<Arc<dyn dive_core::debug::Observer>>,
    unreduced: Option<&str>,
) -> Result<Prepared, Early> {
    // The binder's refusal of random streams under VIEW or SYMMETRY,
    // before binding runs start-up draws.
    if let Some(feature) = dive_model::transformed_randomness(ir, config) {
        return Err(early(result(unsupported(feature), options, ir)));
    }
    // The binder's host: constant definitions and `ASSUME`s
    // draw from the startup stream, which `Init` continues
    // (`03-value-model.md` §6.1).
    let mode = if profile_tlc {
        dive_stdlib::random::RandomMode::Tlc
    } else {
        dive_stdlib::random::RandomMode::Dive
    };
    let host = Arc::new(
        dive_stdlib::host::RunHost::new(
            dive_stdlib::random::Streams::new(options.seed, mode),
            None,
        )
        .with_java_time(options.java_time),
    );
    let defaults = dive_model::BindOptions::dive();
    let bind_options = |host: &Arc<dive_stdlib::host::RunHost>| dive_model::BindOptions {
        eval: options.eval,
        no_deadlock: options.no_deadlock,
        host: Some(Arc::clone(host) as Arc<dyn dive_eval::Host>),
        // The temporal route reports the requested policy, as the binder
        // binds it; it only matters with temporal properties.
        symmetry_liveness: if temporal {
            options.symmetry_liveness
        } else {
            defaults.symmetry_liveness
        },
    };
    // In the default profile the core evaluates the pure constant
    // definitions its roles use only as values, once, when it compiles its
    // plan (issue #846). Under `--compat=tlc` the startup evaluation stays
    // the binder's: the names it meets feed TLC's string order.
    let control = dive_runtime::budget::EvaluationControl::new(
        &options.budget,
        dive_runtime::budget::Phase::Startup,
    )
    .map_err(|error| early(control_failure(error, options, ir)))?;
    let bound = dive_model::bind_for_core(
        Arc::clone(ir),
        config,
        &bind_options(&host),
        !profile_tlc,
        control.clone(),
    )
    .map_err(|failure| {
        let dive_model::CoreBindFailure { error, temporal } = *failure;
        binding_end(ir, options, &control, error, temporal)
    });
    let mut model = match bound {
        Ok(m) => m,
        Err(Err(end)) => return Err(end),
        // An empty bounded `\A` property is the same start-up tautology,
        // found while the binder splits it (#1789).
        Err(Ok(f))
            if temporal
                && f.error.code() == Some(dive_model::Ec::TlcLiveFormulaTautology.code()) =>
        {
            return Err(Early::StartupTautology {
                output: f.output,
                symmetry_liveness: None,
            });
        }
        Err(Ok(f)) => return Err(early(binding_failure(ir, options, &f))),
    };
    // On the temporal route the binder still evaluates the start-up
    // definitions the temporal properties and their checking reach
    // (`dive_model::bind_deferring_constants`); the core keeps the others.
    // TLC creates its model checker after binding, and so does the core:
    // `TLCGet("config")` and the checker's names exist from here on,
    // and the ASSUMEs read the start-up counters.
    model.evaluator.intern_checker_names();
    let run_config = dive_runtime::run::run_config(options, model.settings.check_deadlock);
    model.evaluator.intern_run_config(&run_config);
    host.set_config(Some(run_config));
    dive_runtime::run::startup_counters(&host);
    if debugger.is_some() && !model.implied_temporals.is_empty() {
        return Err(early(result(
            unsupported("compiled debugger with temporal checking"),
            options,
            ir,
        )));
    }
    if options.seen_disk.is_some() && !model.implied_temporals.is_empty() {
        return Err(early(result(
            unsupported("disk seen-state retention with temporal checking"),
            options,
            ir,
        )));
    }
    let mut sym = Symmetry::default();
    // A run with a liveness property is not reduced (D-005), but a misspelled
    // `SYMMETRY` is still an error of the configuration.
    if !model.implied_temporals.is_empty()
        && let Err(error) = model.check_symmetry_name()
    {
        let end = SymmetryEnd::Model(Verdict::from(&error));
        return Err(early(end.into_result(options, ir)));
    }
    if model.symmetry.is_some() && model.implied_temporals.is_empty() {
        // Showing that the model stays the same may evaluate constants.
        let controlled = control
            .enter(&model.evaluator)
            .map_err(|error| early(control_failure(error, options, ir)))?;
        let prepared = symmetry(
            &mut model,
            config,
            profile_tlc,
            options.budget.memory,
            unreduced,
        );
        drop(controlled);
        match prepared {
            Ok(s) => sym = s,
            Err(r) => return Err(early(r.into_result(options, ir))),
        }
    }
    if let Some(feature) = refusal(&model, temporal) {
        return Err(early(result(unsupported(feature), options, ir)));
    }
    // TLC refuses a temporal-level `<=>` (2213) and an action outside the
    // `[]<>A` and `<>[]A` forms (2214) while it converts the formulas, before
    // any ASSUME. The default profile checks both with their TLA+ meaning
    // (D-048); `--compat=tlc` reports TLC's error.
    if temporal
        && profile_tlc
        && let Some(error) = dive_liveness::analyze::startup_formula_error(
            &model,
            options,
            crate::temporal::core_file_configuration().limits,
        )
    {
        let mut r = dive_runtime::bare(Verdict::from(&error), options, ir);
        r.binding_model_error = true;
        dive_runtime::messages(&model.output, &mut r);
        return Err(early(r));
    }
    if let Some(feature) = symmetry_refusal(&model, temporal) {
        return Err(early(result(unsupported(feature), options, ir)));
    }
    // TLC normalizes the temporal properties before it evaluates any ASSUME,
    // and stops with its tautology error (2253) when the normalization has no
    // solutions. Core reports it here, before an ASSUME, `Init` or an
    // invariant could report another error first. Planning is effect-free.
    if temporal
        && dive_liveness::analyze::startup_tautology(
            &model,
            options,
            crate::temporal::core_file_configuration().limits,
        )
    {
        return Err(Early::StartupTautology {
            output: model.output.clone(),
            symmetry_liveness: Some(model.symmetry_liveness().clone()),
        });
    }
    // The core compiles its plan, evaluating the pure ASSUMEs the binding
    // left to it (`Model::deferred_assumptions`, issue #846), before the
    // remaining ASSUMEs are checked. Compiling is pure start-up work (it
    // prints nothing, draws nothing and reads no counter), so a compile
    // failure is reported only after the ASSUMEs pass, as before.
    // The plan is compiled from the bound IR: binding installs the local
    // Java overrides TLC loads (the pinned Hanoi `Bits.class`) on it, and
    // the source IR would evaluate the module's TLA+ body instead.
    let bound_ir = Arc::clone(&model.ir);
    // The run's stop ends the evaluations below: Core's own through
    // `Handoff::startup_control`, the binder's through this scope. The plan is
    // still compiled, so that what it refuses at any budget is reported.
    let controlled = control
        .enter(&model.evaluator)
        .map_err(|error| early(control_failure(error, options, ir)))?;
    let compiled = compile_plan(
        &model,
        &bound_ir,
        options,
        core_opts,
        &mut sym,
        debugger.as_ref(),
    );
    // The core evaluates a leading run of the ASSUMEs, stopping at the first
    // that is not TRUE (TLC's order: an ASSUME may guard the next). One it
    // found FALSE is the first that is not TRUE, and is reported without
    // evaluating it again.
    let (proved, refuted): (&[DefId], _) = match &compiled {
        Ok((_, plan, _)) => (&plan.startup_assumptions, plan.startup_assumption_false),
        Err(_) => (&[], None),
    };
    // The other ASSUMEs are startup evaluation (the binder's,
    // `04-plan-compiler.md` §2): a false or failing one ends the run as the
    // binder reports it, before any search.
    let outcome = match refuted {
        Some(a) => model.evaluator.false_assumption(a),
        None => model.check_assumptions_except(proved),
    };
    drop(controlled);
    let mut assumption_interrupted = false;
    let assumed = match outcome {
        dive_eval::AssumptionOutcome::AllTrue => None,
        dive_eval::AssumptionOutcome::False {
            property, message, ..
        } => Some(Verdict::AssumptionFalse { property, message }),
        dive_eval::AssumptionOutcome::Error { error, .. } if control.owns(&error) => {
            assumption_interrupted = true;
            None
        }
        dive_eval::AssumptionOutcome::Error { error, message, .. } => {
            Some(dive_runtime::classify::assumption_error(&error, message))
        }
    };
    // From `Init` on the live counters are not provided: reading one is
    // refused rather than answered with a count the core does not keep.
    dive_runtime::run::search_counters(&host);
    // The binder's warnings, such as a constant-level invariant's. They are
    // not diagnostics that keep a run off the shortcuts below.
    let warnings = model
        .output
        .iter()
        .filter_map(|m| match m {
            dive_model::Message::Warning { code, message } => Some((code.code(), message.clone())),
            dive_model::Message::Print(_) => None,
        })
        .collect();
    if let Some(v) = assumed {
        // Output printed while evaluating the ASSUMEs has an order the core
        // does not reproduce, so the core does not report it.
        let printed = !model.take_output().is_empty()
            || model
                .output
                .iter()
                .any(|m| matches!(m, dive_model::Message::Print(_)));
        let over_limit = matches!(&v, Verdict::Unsupported { feature }
            if dive_value::refused_for_memory(feature));
        let v = if printed && !over_limit {
            unsupported("output printed at startup before a false or failing ASSUME (core engine)")
        } else {
            v
        };
        let mut failure = result(v, options, ir);
        failure.warnings = warnings;
        // Binding resolved the temporal roles before ASSUME ran. Preserve
        // the declaration for warning 2279 even if no search starts.
        if temporal && model.unreduced_symmetry_liveness() {
            failure.symmetry_liveness = Some(model.symmetry_liveness().clone());
        }
        return Err(early(failure));
    }
    // What the binder printed at start-up (constant definitions, then the
    // ASSUMEs) comes first.
    let mut startup: Vec<String> = model
        .output
        .iter()
        .filter_map(|m| match m {
            dive_model::Message::Print(text) => Some(text.clone()),
            dive_model::Message::Warning { .. } => None,
        })
        .collect();
    startup.extend(model.take_output());
    let (store, mut plan, compile_time) = compiled.map_err(Early::Result)?;
    if let Some(observer) = debugger {
        if let Some(map) = &plan.code.source_map
            && let Err(error) = observer.prepared(map)
        {
            return Err(early(result(
                unsupported(error.message().to_owned()),
                options,
                ir,
            )));
        }
        plan.code.debugger = Some(observer);
    }
    if plan.effects.draws
        && let Err(feature) = arm_draws(&store, &host, ir, options)
    {
        return Err(early(result(unsupported(feature), options, ir)));
    }
    if plan.effects.registers {
        store.set_registers(Arc::new(crate::core_random::CoreRegisters(
            model.evaluator.clone(),
        )));
    }
    Ok(Prepared {
        model,
        host,
        start: Startup {
            sym,
            output: startup,
            warnings,
        },
        store,
        plan,
        compile_time,
        assumption_interrupted,
    })
}

/// The run cannot own the evaluator's control: a bug.
fn control_failure(
    error: dive_eval::HostControlConflict,
    options: &CheckOptions,
    ir: &Ir,
) -> CheckResult {
    result(
        Verdict::InternalError {
            message: error.to_string(),
        },
        options,
        ir,
    )
}

/// Tells the ordinary failure of a controlled binding, returned as `Ok`, from
/// the run's stop and the binder's own errors.
fn binding_end(
    ir: &Ir,
    options: &CheckOptions,
    control: &dive_runtime::budget::EvaluationControl,
    error: dive_model::ControlledBindError,
    temporal: Option<dive_model::SymmetryLivenessResolution>,
) -> Result<Box<dive_model::Failure>, Early> {
    let message = error.to_string();
    match error {
        dive_model::ControlledBindError::Binding(failure) => return Ok(failure),
        dive_model::ControlledBindError::Interrupted { error, output } => {
            if let Some(verdict) = control.verdict(&error) {
                return Err(Early::Stopped(Box::new(BindingStop {
                    verdict,
                    output,
                    temporal,
                })));
            }
        }
        dive_model::ControlledBindError::EvaluationFailure { .. }
        | dive_model::ControlledBindError::ControlConflict { .. } => {}
    }
    Err(early(result(
        Verdict::InternalError { message },
        options,
        ir,
    )))
}

/// The stop of a budget that start-up work (binding, constant folding,
/// compiling the plan, the ASSUMEs) has already spent: phase
/// `check-startup`, before `Init` is evaluated, rather than at the search's
/// first poll (#968). `None` while the budget holds; start-up has then
/// ended, and a test deadline held until the search starts counting.
pub(crate) fn startup_stop(options: &CheckOptions) -> Option<Verdict> {
    match options.budget.poll() {
        Ok(None) => {
            options
                .budget
                .release_held_time(dive_runtime::budget::HoldPoint::Search);
            None
        }
        Ok(Some(exhausted)) => Some(Verdict::Stopped(Box::new(
            exhausted.during(dive_runtime::budget::Phase::Startup),
        ))),
        Err(error) => Some(Verdict::BudgetMeasurement { error }),
    }
}

/// The hand-off, the store and the compiled plan, with the compile time; the
/// `Err` is the run's result, reported after the ASSUMEs pass.
fn compile_plan(
    model: &dive_model::Model,
    ir: &Arc<Ir>,
    options: &CheckOptions,
    core_opts: dive_core::Opts,
    sym: &mut Symmetry,
    debugger: Option<&Arc<dyn dive_core::debug::Observer>>,
) -> Result<(Arc<dive_core::Store>, dive_core::Plan, std::time::Duration), Box<CheckResult>> {
    let mut h = match handoff(model, ir, std::mem::take(&mut sym.maps)) {
        Ok(h) => h,
        Err(e) => return Err(Box::new(result(unsupported(e), options, ir))),
    };
    for value in h.precomputed.values_mut() {
        if let Some(compact) = crate::core_record_types::compact(value, &model.evaluator) {
            *value = compact;
        }
    }
    h.startup_control = Some(search_work_control(&options.budget));
    let store = match store_for(model, core_opts.hashcons, semantics(&options.eval)) {
        Ok(s) => Arc::new(s),
        Err(message) => {
            return Err(Box::new(result(
                Verdict::InternalError { message },
                options,
                ir,
            )));
        }
    };
    let compile_started = Instant::now();
    let compiled = if debugger.is_some() {
        dive_core::compile::compile_debug(&h, Arc::clone(&store), core_opts)
    } else {
        dive_core::compile::compile_with_split_filter_parameters(
            &h,
            Arc::clone(&store),
            core_opts,
            |v| model.evaluator.split_filter_parameters(v),
        )
    };
    match compiled {
        Ok(plan) => Ok((store, plan, compile_started.elapsed())),
        Err(e) => {
            let v = match e.into_parts() {
                (dive_core::ErrorKind::Stop, _) => {
                    startup_stop(options).unwrap_or_else(|| Verdict::InternalError {
                        message: "the compiler stopped within the run's limits".to_owned(),
                    })
                }
                (dive_core::ErrorKind::Internal, message) => Verdict::InternalError { message },
                (_, message) => unsupported(message),
            };
            Err(Box::new(result(v, options, ir)))
        }
    }
}

/// What a core search ran with, for its report.
pub(crate) struct Search<'a> {
    pub(crate) ir: &'a Arc<Ir>,
    pub(crate) config: &'a dive_config::ModelConfig,
    pub(crate) options: &'a CheckOptions,
    pub(crate) profile_tlc: bool,
    pub(crate) workers: usize,
    pub(crate) explore_started: Instant,
}

/// What the start-up adds to a report: `SYMMETRY`'s warnings and use, and
/// the binder's output and warnings.
#[derive(Clone)]
pub(crate) struct Startup {
    sym: Symmetry,
    output: Vec<String>,
    warnings: Vec<(u32, String)>,
}

impl Startup {
    pub(crate) fn has_diagnostics(&self) -> bool {
        !self.output.is_empty() || !self.sym.warnings.is_empty()
    }
}

/// Ordinary file checks honor the process-level strategy override. Reuse
/// receipts in this API carry only the unmodified compiled default policy.
pub(crate) fn edit_policy() -> Result<(), &'static str> {
    if std::env::var_os("DIVE_CORE_OPT").is_some() {
        return Err("DIVE_CORE_OPT overrides the fixed reuse policy");
    }
    Ok(())
}

/// Whole-source admission before binding can evaluate a constant or assumption.
/// A file module with a standard module's name can activate native overrides
/// even when its literal TLA+ body appears pure.
pub(crate) fn edit_input_refusal(
    ir: &Arc<Ir>,
    cfg: &dive_config::ModelConfig,
) -> Option<&'static str> {
    use dive_ir::{Effects, OpRef, StdOp, std_op::Phase};
    fn outside(op: StdOp) -> bool {
        op.impure()
            || !matches!(
                op.module(),
                "Naturals" | "Integers" | "FiniteSets" | "Sequences"
            )
    }
    if let Err(reason) = edit_policy() {
        return Some(reason);
    }
    if ir.modules().iter().any(|m| {
        !m.standard
            && StdOp::ALL
                .iter()
                .any(|op| op.module() == m.name && op.phase() != Phase::Native)
    }) {
        return Some("source module shadows a native standard module");
    }
    if ir
        .defs()
        .iter()
        .any(|d| d.effects.contains(Effects::IMPURE) || d.std.is_some_and(outside))
        || ir.nodes().iter().any(|n| {
            n.effects.contains(Effects::IMPURE)
                || n.expr
                    .op_refs()
                    .into_iter()
                    .any(|op| matches!(op,OpRef::Std(s) if outside(*s)))
        })
    {
        return Some("source includes an impure or unadmitted native operation");
    }
    let recipe =
        dive_model::Recipe::new(ir.clone(), cfg.clone(), dive_eval::Options::dive(), false);
    recipe
        .has_randomness()
        .then_some("source or configuration may invoke randomness")
}

/// The checks a `VIEW` quotient must be certified for before a safety
/// success counts (D-058): each invariant (`INVARIANT` and the `[]P` parts
/// of `PROPERTY`s) as a state atom, and each action property `[][A]_v` as
/// an action atom. The search checks them only on the states it keeps and
/// the steps out of them.
pub(crate) fn view_safety_atoms(
    model: &dive_model::Model,
) -> Vec<dive_liveness::plan::PredicateAtom> {
    let atom = |pred: &dive_model::Pred, kind| dive_liveness::plan::PredicateAtom {
        pred: pred.clone(),
        kind,
        test: dive_liveness::plan::AtomTest::Predicate,
    };
    model
        .invariants
        .iter()
        .map(|n| atom(&n.pred, dive_liveness::formula::AtomKind::State))
        .chain(
            model
                .implied_actions
                .iter()
                .map(|n| atom(&n.pred, dive_liveness::formula::AtomKind::Action)),
        )
        .collect()
}

/// The initial predicates of `PROPERTY`s as state atoms, which the search
/// checks only on the initial states it keeps (D-058).
pub(crate) fn view_initial_atoms(
    model: &dive_model::Model,
) -> Vec<dive_liveness::plan::PredicateAtom> {
    model
        .implied_inits
        .iter()
        .map(|n| dive_liveness::plan::PredicateAtom {
            pred: n.pred.clone(),
            kind: dive_liveness::formula::AtomKind::State,
            test: dive_liveness::plan::AtomTest::Predicate,
        })
        .collect()
}

/// What replaces a safety success under a `VIEW` (D-058). The search checks
/// invariants and action properties only on the states it keeps and the
/// steps out of them, so the success holds only when the `VIEW` is
/// certified for them ([`crate::core_view::certify_safety`]). Otherwise it
/// is refused as an uncertified `VIEW`, and `crate::check` checks the
/// concrete graph. A violation the search finds is a real state or step and
/// stands. With temporal properties, the liveness route certifies the
/// quotient for these checks with its own atoms. `captured` is the
/// search's own graph when it captured one ([`view_safety_capture`]).
pub(crate) fn uncertified_view_safety(
    model: &dive_model::Model,
    verdict: &Verdict,
    options: &CheckOptions,
    captured: Option<(&NativeGraph, &mut NativeValues<'_>)>,
) -> Option<Verdict> {
    if *verdict != Verdict::Success || model.view.is_none() || !model.implied_temporals.is_empty() {
        return None;
    }
    view_safety_refusal(model, &view_safety_atoms(model), options, captured)
}

/// Whether the safety search of `prepared` captures its behavior graph, so
/// that the `VIEW` certificate reads the search's own classes instead of
/// rebuilding them with a second search (#1896). That is under a `VIEW`,
/// whose every success needs the certificate, when the capture runs as the
/// temporal route's would: at the requested width, with no effects, sampling, debugger,
/// distributed workers, or spilled or reclaimed storage. Otherwise the
/// certificate rebuilds the classes ([`crate::core_view::certify_safety`]).
pub(crate) fn view_safety_capture(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    prepared: &Prepared,
    plain: bool,
) -> bool {
    let model = &prepared.model;
    plain
        && model.implied_temporals.is_empty()
        && model.symmetry.is_none()
        && !prepared.plan.effects.any
        && model.view.is_some()
        && options.seen_disk.is_none()
        && options.store_compact_bytes.is_none()
        && !options.independent_frontier
        && options.frontier_memory_bytes.is_none()
        && options.frontier_directory.is_none()
        && options.candidate_memory_bytes.is_none()
        && options.candidate_directory.is_none()
        && options.predecessor_memory_bytes.is_none()
        && options.predecessor_directory.is_none()
        && crate::core_temporal::capture_width(options, prepared)
            .one_worker
            .is_none()
        && crate::core_temporal::static_refusal(ir, config, options, prepared).is_none()
}

/// Why a `VIEW` is not certified for a model with a `SYMMETRY` reduction.
pub(crate) const VIEW_WITH_SYMMETRY: &str = "the VIEW certificate does not cover SYMMETRY";

/// The verdict that replaces a safety success under a `VIEW` whose classes
/// are not certified for `atoms`: the uncertified-`VIEW` refusal, or the
/// run budget's stop. `None` without a `VIEW` or when the
/// certificate holds.
pub(crate) fn view_safety_refusal(
    model: &dive_model::Model,
    atoms: &[dive_liveness::plan::PredicateAtom],
    options: &CheckOptions,
    captured: Option<(&NativeGraph, &mut NativeValues<'_>)>,
) -> Option<Verdict> {
    // Even with nothing configured to check, a success says that no state
    // raises an error in `Next`, and the search evaluates `Next` only on
    // the states it keeps; with deadlock checking, a state it does not keep
    // may also have no successor where its class's representative has one.
    // The certificate's matching successors cover both.
    model.view.as_ref()?;
    let reason = if model.symmetry.is_some() {
        VIEW_WITH_SYMMETRY.to_owned()
    } else {
        match crate::core_view::certify_safety(model, atoms, options, captured) {
            Ok(()) => return None,
            Err(Ok(reason)) => reason,
            Err(Err(verdict)) => return Some(verdict),
        }
    };
    Some(unsupported(format!(
        "{}{reason} (core)",
        crate::core_temporal::VIEW_UNCERTIFIED
    )))
}

/// The safety result of a core search, as a `dive_runtime::CheckResult`.
///
/// A `FALSE` constant invariant is an error of the model before any state.
/// When start-up could not evaluate one within the memory limit and the
/// search ended before it did, nothing found in an initial state is reported:
/// a larger limit could show the model error.
pub(crate) fn safety_result(
    search: &Search<'_>,
    model: &dive_model::Model,
    store: &Arc<dive_core::Store>,
    plan: &dive_core::Plan,
    start: Startup,
    out: dive_explore::Outcome,
) -> CheckResult {
    let expanded = out.expanded;
    let result = ended_result(search, model, store, plan, start, out);
    // Every invariant was TRUE in the states expanded.
    if expanded
        || result.binding_model_error
        || matches!(result.verdict, Verdict::Success | Verdict::Stopped(_))
    {
        return result;
    }
    let stop = model
        .invariants
        .iter()
        .filter_map(|i| oversized_invariant(search.ir, model, i))
        .find_map(|refusal| {
            search.options.budget.set_over_limit(
                refusal,
                dive_runtime::budget::Phase::Startup,
                search.explore_started.elapsed(),
            )
        });
    match stop {
        Some(stop) => {
            let mut stopped =
                self::result(Verdict::Stopped(Box::new(stop)), search.options, search.ir);
            stopped.warnings = result.warnings;
            stopped.output = result.output;
            stopped
        }
        None => result,
    }
}

/// [`safety_result`] from how the search ended.
#[allow(
    clippy::too_many_lines,
    reason = "the endings of a core search, in order"
)]
fn ended_result(
    search: &Search<'_>,
    model: &dive_model::Model,
    store: &Arc<dive_core::Store>,
    plan: &dive_core::Plan,
    start: Startup,
    mut out: dive_explore::Outcome,
) -> CheckResult {
    let expanded = out.expanded;
    let Search {
        ir,
        config,
        options,
        profile_tlc,
        workers,
        explore_started,
    } = *search;
    let inline_roots = out.metrics.inline_graph_roots;
    let ordered_width = out.metrics.ordered_print_workers;
    let wave_width = out.metrics.max_wave_workers;
    let initial_width = out.metrics.initial_workers;
    let thread_shortage = out.metrics.wave_thread_shortage;
    let searched_result = |verdict| {
        let mut report = result(verdict, options, ir);
        if options.sequential && workers == 1 {
            report.workers.used = 1;
            report.workers.sequential = true;
            report.workers.reason = Some("--sequential requested inline checking".into());
        } else if thread_shortage {
            report.workers.used = wave_width;
            report.workers.reason = Some(
                "the operating system limited expansion worker threads in at least one wave".into(),
            );
        } else if workers > 1 && expanded && ordered_width == Some(1) {
            report.workers.used = 1;
            report.workers.reason = Some(
                "each expanded level had fewer sources than workers, so one worker expanded it in order for diagnostic output".into(),
            );
        } else if plan.effects.any && ordered_width.is_none() && workers > 1 {
            report.workers.used = 1;
            report.workers.reason = Some(if plan.effects.prints {
                "the specification prints (Print or PrintT): the core keeps TLC's order of the output with one worker".into()
            } else if plan.effects.draws {
                "the specification draws (RandomElement or a Randomization operator): the core draws in TLC's order with one worker"
                .into()
            } else {
                "the specification uses TLCSet or TLCGet: the core keeps TLC's order of their effects with one worker".into()
            });
        } else if let Some(roots) = inline_roots {
            report.workers.sequential = true;
            report.workers.used = 1;
            report.workers.reason = Some(format!(
                "temporal capture has {roots} initial states and short, non-enumerating actions. One worker expands and commits each source inline"
            ));
        } else if initial_width > 1 && !expanded {
            report.workers.used = initial_width;
            report.workers.reason = Some(
                "the run used parallel Init and ended before expanding successor states".into(),
            );
        } else if workers > 1 && !expanded {
            report.workers.used = 1;
            report.workers.reason = Some(
                "the run ended in Init, which one worker evaluates, before any parallel level"
                    .into(),
            );
        } else {
            report.workers.used = workers;
            report.workers.reason = None;
        }
        report
    };
    let Startup {
        mut sym,
        output: startup,
        mut warnings,
    } = start;
    let budget = &options.budget;
    let storage_failed = !out.metrics.storage.candidates.failures.is_empty()
        || !out.metrics.storage.reclamation.failures.is_empty()
        || out
            .metrics
            .distributed
            .as_ref()
            .is_some_and(|facts| !facts.failures.is_empty())
        || !out.metrics.storage.predecessor_failures.is_empty()
        || !out.metrics.storage.frontier.failures.is_empty()
        || out
            .metrics
            .storage
            .seen
            .as_ref()
            .is_some_and(|usage| usage.first_failure.is_some());
    let owned_budget = matches!(
        &out.verdict,
        dive_explore::Verdict::Budget | dive_explore::Verdict::TraceBudget
    ) || matches!(
        &out.verdict,
        dive_explore::Verdict::Unsupported { feature }
            if dive_value::refused_for_memory(feature)
    ) || storage_failed;
    let failed = out.verdict == dive_explore::Verdict::Failed;
    let ended_by_check = matches!(
        out.verdict,
        dive_explore::Verdict::InvariantViolated { .. }
            | dive_explore::Verdict::PropertyViolatedInitially { .. }
            | dive_explore::Verdict::ActionPropertyViolated { .. }
            | dive_explore::Verdict::Deadlock
    );
    // A reached owned budget publishes observed prefix facts, not a model
    // verdict or an effect/replay parity claim. Preserve that stop and output.
    //
    // Evaluating a step again reads what the search left in a register, not
    // what the search read there. A register that is only written, or keeps
    // its start-up value and is read in `Init`, does not matter: the
    // independent validator then decides whether the violation is reported
    // (`certify_register_word`). An evaluation error is also replayed in the
    // order of the search, which would write the registers again.
    if !owned_budget
        && (ended_by_check && (store.register_read_after_init() || store.registers_vary())
            || failed && (plan.effects.register_changes || store.register_read_after_init()))
    {
        return searched_result(unsupported(
            "TLCSet or TLCGet in a run that does not end in success (M1 core)",
        ));
    }
    if failed && plan.effects.prints && !owned_budget && !out.printed.is_empty() {
        // The replay of an evaluation error does not reproduce its printed
        // lines yet. A search that printed nothing is exempt.
        //
        // A refusal may come from a dependence on the order of the permuted
        // values that was discarded, which the search without the reduction
        // does not have.
        if let Some(refused) = discarded_dependence(store) {
            return searched_result(refused);
        }
        return searched_result(unsupported(
            "Print or PrintT in a run that ends in an evaluation error (M1 core)",
        ));
    }
    if let dive_explore::Verdict::InvariantViolated { property, .. } = &out.verdict
        && model
            .invariants
            .iter()
            .any(|i| i.name == *property && oversized_invariant(ir, model, i).is_some())
    {
        return false_constant_invariant(property, options, ir, &model.output);
    }
    let verdict = match out.verdict {
        dive_explore::Verdict::Success => Verdict::Success,
        dive_explore::Verdict::InvariantViolated { property, initial } => {
            Verdict::InvariantViolated { property, initial }
        }
        dive_explore::Verdict::CheckpointPaused { next_level } => Verdict::ResourceLimit {
            message: format!(
                "native checkpoint paused before source level {next_level}; search is incomplete"
            ),
        },
        dive_explore::Verdict::CheckpointError { message } => Verdict::ResourceLimit { message },
        dive_explore::Verdict::Deadlock => Verdict::Deadlock,
        dive_explore::Verdict::NoNextAction => Verdict::ModelError {
            code: 2115,
            name: "TLC_STATES_AND_NO_NEXT_ACTION".into(),
            message: "No next state actions defined to generate successor states from.".into(),
        },
        dive_explore::Verdict::PropertyViolatedInitially { property } => {
            Verdict::PropertyViolatedInitially { property }
        }
        dive_explore::Verdict::ActionPropertyViolated { property } => {
            Verdict::ActionPropertyViolated { property }
        }
        dive_explore::Verdict::Failed => Verdict::InternalError {
            message: "a core failure without its site".into(),
        },
        dive_explore::Verdict::Unsupported { feature } => budget.or_set_over_limit(
            unsupported(feature),
            dive_runtime::budget::Phase::Search,
            explore_started.elapsed(),
        ),
        dive_explore::Verdict::Budget | dive_explore::Verdict::TraceBudget => {
            let phase = if out.verdict == dive_explore::Verdict::TraceBudget {
                dive_runtime::budget::Phase::Trace
            } else {
                dive_runtime::budget::Phase::Search
            };
            match budget.poll() {
                Ok(Some(exhausted)) => Verdict::Stopped(Box::new(exhausted.during(phase))),
                Err(error) => Verdict::BudgetMeasurement { error },
                Ok(None) => Verdict::InternalError {
                    message: "the core stopped for a budget that is not exhausted".into(),
                },
            }
        }
        dive_explore::Verdict::Admission {
            limit,
            max,
            observed,
        } => Verdict::Stopped(Box::new(dive_runtime::budget::Stopped {
            resource: match limit {
                dive_explore::Limit::States => dive_runtime::budget::Resource::States,
                dive_explore::Limit::Depth => dive_runtime::budget::Resource::Depth,
            },
            limit: max,
            observed,
            elapsed_ms: u64::try_from(explore_started.elapsed().as_millis()).unwrap_or(u64::MAX),
            phase: dive_runtime::budget::Phase::Search,
            set: None,
        })),
        dive_explore::Verdict::Internal { message } if storage_failed => {
            Verdict::ResourceLimit { message }
        }
        dive_explore::Verdict::Internal { message } => Verdict::InternalError { message },
        // The safety route has no graph sink.
        dive_explore::Verdict::GraphStop | dive_explore::Verdict::PrefixStop { .. } => {
            Verdict::InternalError {
                message: "a graph stop without a graph sink".into(),
            }
        }
    };
    let mut counted = matches!(
        verdict,
        Verdict::Success
            | Verdict::InvariantViolated { .. }
            | Verdict::PropertyViolatedInitially { .. }
            | Verdict::ActionPropertyViolated { .. }
            | Verdict::Deadlock
            | Verdict::ModelError { code: 2115, .. }
            | Verdict::Stopped(_)
            | Verdict::ResourceLimit { .. }
    );
    let mut verdict = verdict;
    let mut in_init = matches!(
        verdict,
        Verdict::InvariantViolated { initial: true, .. }
            | Verdict::PropertyViolatedInitially { .. }
            | Verdict::ModelError { code: 2115, .. }
    ) || (matches!(verdict, Verdict::Stopped(_) | Verdict::ResourceLimit { .. })
        && out.in_init);
    let mut trace = out.trace.take();
    let mut stats = out.stats;
    // Whether the trace ends in the successor a check failed on.
    let mut then = matches!(
        verdict,
        Verdict::InvariantViolated { initial: false, .. } | Verdict::ActionPropertyViolated { .. }
    );
    if let Some(f) = out.failure.as_ref().filter(|_| failed) {
        match crate::core_ending::ending(model, store, f, out.replayed.as_ref(), budget) {
            Ok(end) => {
                verdict = end.verdict;
                in_init = end.in_init;
                counted = true;
                then = end.with && f.state.is_some() && !in_init;
                if !end.with
                    && f.state.is_some()
                    && let Some(Ok(t)) = &mut trace
                {
                    t.pop();
                }
                if let Some(rp) = &out.replayed {
                    stats.distinct += rp.distinct;
                    stats.left_on_queue += rp.queued;
                }
                if in_init {
                    // After an error in the initial states TLC prints its
                    // statistics: every state it inserted is on the queue,
                    // and the depth is 1 once a state was generated.
                    stats.left_on_queue = stats.distinct;
                    stats.depth = u64::from(stats.generated > 0);
                }
            }
            Err(end) => {
                verdict = end;
                if matches!(verdict, Verdict::Stopped(_)) {
                    counted = true;
                    trace = None;
                }
            }
        }
    }
    // The boundary for a plan that draws: TLC rebuilds
    // a trace whose predecessor is initial from the original state object,
    // whose stream is already consumed, so its last state can go missing
    // (see `docs/tlc-differences.md`). The core refuses it by name,
    // with the stop's statistics and a note, and drops the trace.
    let mut draw_note = None;
    if plan.effects.draws
        && then
        && verdict.is_verdict()
        && matches!(&trace, Some(Ok(t)) if t.len() == 2)
    {
        draw_note = Some(format!(
            "The search ended with: {verdict}. Its first-successor random trace has an unproved TLC replay/printing contract. Statistics record that stopping prefix, not a completed certification."
        ));
        verdict = unsupported("TLC initial-predecessor random counterexample replay is not proved");
        trace = None;
    }
    // What discarded the dependence may also have made another error of it.
    if match &verdict {
        Verdict::Success | Verdict::EvaluationError { .. } => true,
        Verdict::Unsupported { feature } => !feature.contains(dive_core::PERMUTED_ORDER),
        _ => false,
    } && let Some(refused) = discarded_dependence(store)
    {
        verdict = refused;
    }
    let prints = !in_init || matches!(verdict, Verdict::EvaluationError { .. });
    let mut r = searched_result(verdict);
    crate::core_ending::identify(model, &mut r, out.violated, out.failure.as_ref());
    r.predecessor = dive_runtime::PredecessorUsage {
        storage: out.metrics.storage.predecessor,
        failures: out.metrics.storage.predecessor_failures.clone(),
        deciding_event_before_failure: out.metrics.storage.predecessor_deciding_event.clone(),
        deciding_property_before_failure: out.metrics.storage.predecessor_deciding_property.clone(),
        cleanup_completed: out.metrics.storage.predecessor_cleanup_completed,
    };
    let frontier = &out.metrics.storage.frontier;
    r.frontier = dive_runtime::FrontierUsage {
        memory_bytes_per_queue: frontier.memory_bytes_per_queue,
        max_record_bytes: frontier
            .memory_bytes_per_queue
            .map(|_| dive_store::spill::MAX_RECORD_BYTES),
        peak_retained_bytes: frontier.peak_retained_bytes,
        retained_bytes: frontier.retained_bytes,
        spilled_bytes: frontier.spilled_bytes,
        failures: frontier.failures.clone(),
        deciding_event_before_failure: frontier.deciding_event_before_failure.clone(),
        deciding_property_before_failure: frontier.deciding_property_before_failure.clone(),
    };
    // Under --compat=tlc only: the default profile reports Core's general
    // class as a plain evaluation error (D-061).
    if profile_tlc
        && matches!(
            &r.verdict,
            Verdict::EvaluationError {
                site: dive_runtime::ErrorSite::Invariant,
                code: 2103,
                reported: 2102,
                verified: false,
                ..
            }
        )
    {
        r.notes.push("The initial invariant's diagnostic context has no proved deciding class or formal behavior word; its original cause/context, physical exit and stopping counts are retained.".into());
    }
    r.notes.extend(draw_note);
    r.warnings.append(&mut warnings);
    sym.report(&mut r);
    r.output = startup;
    r.output.extend(out.printed.iter().cloned());
    for (var, at) in &out.warnings {
        let name = plan.vars.get(usize::from(*var)).map_or("?", String::as_str);
        r.output.push(format!(
            "Warning: The variable {name} was changed while it is specified as UNCHANGED at\n{}",
            model.evaluator.location(ExprId(*at))
        ));
    }
    if counted {
        r.stats = Some(Stats {
            generated: stats.generated,
            distinct: stats.distinct,
            left_on_queue: stats.left_on_queue,
            depth: stats.depth,
            initial_generated: stats.initial_generated,
        });
        r.tlc_prints_stats = prints;
    }
    if counted
        && let Some(trace) = trace
            .as_ref()
            .filter(|t| !matches!(t, Ok(t) if t.is_empty()))
    {
        let reconstructed = trace
            .as_ref()
            .map_err(trace_error)
            .and_then(|t| counterexample(model, store, t, budget))
            .and_then(|mut cx| {
                let ctx = model.evaluator.options().ctx;
                let mut heap = dive_core::Heap::new(Arc::clone(store), false, false);
                cx.ending_draws = out
                    .ending_draws
                    .iter()
                    .map(|action| {
                        trace_checkpoint(budget)?;
                        action
                            .iter()
                            .map(|&h| to_value(&mut heap, model, h, ctx).map_err(trace_error))
                            .collect::<Result<Vec<_>, _>>()
                    })
                    .collect::<Result<_, _>>()?;
                Ok(cx)
            });
        match reconstructed {
            Ok(cx) => r.counterexample = Some(cx),
            Err(verdict) => {
                if matches!(verdict, Verdict::InternalError { .. }) {
                    r.stats = None;
                }
                r.verdict = verdict;
                r.tlc_prints_stats = false;
            }
        }
    }
    // ALIAS is not applied: the counterexample shows the states
    // themselves and the report says so.
    if r.counterexample.is_some()
        && let Some(alias) = &config.alias
    {
        r.notes.push(format!(
            "ALIAS {} is not applied: the counterexample shows the states themselves (not implemented yet).",
            alias.text
        ));
    }
    // The canonical-order qualification of a stop in the default
    // profile (`dive_runtime::note_canonical_stop`); under `--compat=tlc`
    // TLC's order needs no note.
    if !profile_tlc && r.verdict.is_verdict() && r.verdict != Verdict::Success {
        r.notes.push(CANONICAL_STOP_NOTE.to_owned());
    }
    r
}

/// The refusal of a search in which an evaluation depended on the order of
/// the values the reduction permutes. Such an evaluation normally ends the
/// search itself; one that did not was discarded by what it stands in.
pub(crate) fn discarded_dependence(store: &dive_core::Store) -> Option<Verdict> {
    store.order_of_permuted_used().then(|| {
        unsupported(format!(
            "{}an expression whose value was discarded",
            dive_core::PERMUTED_ORDER
        ))
    })
}

/// What the model depends on, when a search with the `SYMMETRY` reduction
/// ended because an evaluation needed the order of the permuted values.
fn permuted_dependence(outcome: &CoreOutcome) -> Option<String> {
    let CoreOutcome::Checked(result) = outcome else {
        return None;
    };
    let Verdict::Unsupported { feature } = &result.verdict else {
        return None;
    };
    let (_, what) = feature.split_once(dive_core::PERMUTED_ORDER)?;
    Some(format!("the model depends on {what}"))
}

/// The evaluation error that ended a search with the `SYMMETRY` reduction.
fn error_under_reduction(outcome: &CoreOutcome) -> Option<String> {
    let CoreOutcome::Checked(result) = outcome else {
        return None;
    };
    let reduced = result
        .symmetry_use
        .as_ref()
        .is_some_and(|used| used.unreduced.is_none());
    match &result.verdict {
        Verdict::EvaluationError { message, .. } if reduced => Some(message.clone()),
        _ => None,
    }
}

/// Runs the core engine. A search with the `SYMMETRY` reduction that meets a
/// choice among the permuted values, or in the default profile an evaluation
/// error, is run again without the reduction (D-016). The error is then the
/// one of the model as written, with its trace. Both searches share the time
/// and memory budget, and nothing of the first is reported. An error in a
/// model that has printed or uses registers is refused by name in
/// [`safety_result`], so it starts no second search. No file is written and no
/// command run twice: the binder gives no model with such an operator the
/// reduction (`StdOp::renaming`).
#[allow(
    clippy::too_many_arguments,
    reason = "the shared backend stages include explicit identity-bound distributed policy"
)]
pub(crate) fn check(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    profile_tlc: bool,
    switches: Option<&str>,
    sample: Option<usize>,
    silent_assertion: bool,
    route: Option<crate::core_temporal::Route>,
    distributed: Option<(&crate::DistributedOptions, &str)>,
    debugger: Option<&Arc<dyn dive_core::debug::Observer>>,
) -> (CoreOutcome, CoreRun) {
    let started = Instant::now();
    let run = |unreduced: Option<&str>| {
        check_once(
            ir,
            config,
            options,
            profile_tlc,
            switches,
            sample,
            silent_assertion,
            route,
            distributed,
            debugger,
            unreduced,
        )
    };
    let first = run(None);
    // A debugger has already observed the first search.
    if debugger.is_some() {
        return first;
    }
    let error = if profile_tlc {
        None
    } else {
        error_under_reduction(&first.0)
    };
    let Some(reason) = permuted_dependence(&first.0).or_else(|| {
        error
            .is_some()
            .then(|| "the search with it met an evaluation error".to_owned())
    }) else {
        return first;
    };
    drop(first);
    let (mut outcome, run) = run(Some(&reason));
    if let CoreOutcome::Checked(result) = &mut outcome {
        result.elapsed = started.elapsed();
        if let Some(error) = error
            && !result.verdict.is_verdict()
        {
            result.notes.push(format!(
                "An earlier search, with SYMMETRY, met an evaluation error that this one stopped too early to confirm: {error}"
            ));
        }
    }
    (outcome, run)
}

/// One search of [`check`]; `unreduced` says why it is without `SYMMETRY`.
#[allow(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "the shared backend stages include explicit identity-bound distributed policy"
)]
fn check_once(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    profile_tlc: bool,
    switches: Option<&str>,
    sample: Option<usize>,
    silent_assertion: bool,
    route: Option<crate::core_temporal::Route>,
    distributed: Option<(&crate::DistributedOptions, &str)>,
    debugger: Option<&Arc<dyn dive_core::debug::Observer>>,
    unreduced: Option<&str>,
) -> (CoreOutcome, CoreRun) {
    let started = Instant::now();
    let text = switches
        .map(str::to_owned)
        .or_else(|| std::env::var("DIVE_CORE_OPT").ok());
    let core_opts = match text {
        Some(text) => match dive_core::Opts::parse(&text) {
            Ok(o) => o,
            Err(e) => {
                return (
                    CoreOutcome::Checked(Box::new(result(
                        unsupported(format!("DIVE_CORE_OPT: {e}")),
                        options,
                        ir,
                    ))),
                    CoreRun::default(),
                );
            }
        },
        None => dive_core::Opts::default(),
    };
    let core_opts = dive_core::Opts {
        memo_cap: memo_cap(options.budget.memory, options.workers.max(1)),
        ..core_opts
    };
    let mut run = CoreRun {
        opts: core_opts.describe(),
        metrics: Json::Null,
        searched: false,
        sample: Json::Null,
        registers: false,
        register_changes: false,
    };
    let finish = |mut r: CheckResult| {
        r.elapsed = started.elapsed();
        CoreOutcome::Checked(Box::new(r))
    };
    if let Some(feature) = option_refusal(options, profile_tlc) {
        return (finish(result(unsupported(feature), options, ir)), run);
    }
    let prepared = match prepare_observed(
        ir,
        config,
        options,
        profile_tlc,
        core_opts,
        route.is_some(),
        debugger.cloned(),
        unreduced,
    ) {
        Ok(p) => p,
        Err(early) => {
            return match early {
                Early::Result(r) => (finish(*r), run),
                Early::Stopped(stop) => {
                    // As below, a distributed run's identity refusals hold at
                    // any budget.
                    if let Some((_, config_hash)) = &distributed
                        && let Err(verdict) = crate::core_worker::identity(
                            ir,
                            config,
                            options,
                            config_hash,
                            core_opts,
                        )
                    {
                        return (finish(result(verdict, options, ir)), run);
                    }
                    (stop.into_outcome(options, ir, started, route), run)
                }
                Early::StartupTautology {
                    output,
                    symmetry_liveness,
                } => {
                    let checks = route_checks(route);
                    (
                        CoreOutcome::TemporalFailure(Box::new(
                            crate::temporal::core_startup_tautology(
                                started,
                                checks,
                                symmetry_liveness,
                                output,
                            ),
                        )),
                        run,
                    )
                }
            };
        }
    };
    run.registers = prepared.plan.effects.registers;
    run.register_changes = prepared.plan.effects.register_changes;
    if (options.store_compact_bytes.is_some() || options.independent_frontier)
        && (prepared.plan.effects.any || !prepared.model.implied_temporals.is_empty())
    {
        return (
            finish(result(
                unsupported("Store reclamation with runtime effects or native temporal capture"),
                options,
                ir,
            )),
            run,
        );
    }
    if distributed.is_some()
        && let Some(feature) = distributed_model_refusal(&prepared.plan, &prepared.model)
    {
        return (finish(result(unsupported(feature), options, ir)), run);
    }
    if !prepared.model.implied_temporals.is_empty()
        && let Some(feature) = temporal_storage_refusal(options)
    {
        return (finish(result(unsupported(feature), options, ir)), run);
    }
    if prepared.plan.effects.registers && sample.is_some() {
        return (
            finish(result(
                unsupported("--core-sample with TLCSet or TLCGet (M1 core)"),
                options,
                ir,
            )),
            run,
        );
    }
    if prepared.plan.effects.draws && sample.is_some() {
        return (
            finish(result(
                unsupported(
                    "--core-sample with RandomElement or a Randomization operator (M1 core)",
                ),
                options,
                ir,
            )),
            run,
        );
    }
    if route
        .flatten()
        .is_some_and(|(_, _, roots)| roots != dive_explore::storage::InitialStates::All)
        && (prepared.model.implied_temporals.is_empty()
            || dive_runtime::admission::effectful(&prepared.model))
    {
        return (
            finish(result(
                unsupported(
                    "cold fair search requires pure source with a configured temporal property",
                ),
                options,
                ir,
            )),
            run,
        );
    }
    if let Some(route) = route
        && !prepared.model.implied_temporals.is_empty()
    {
        // A start-up stop is reported before the temporal route plans
        // (#968), but after its refusals, which hold at any budget.
        if let Some(feature) = crate::core_temporal::static_refusal(ir, config, options, &prepared)
        {
            return (finish(result(unsupported(feature), options, ir)), run);
        }
        if let Some(verdict) = startup_stop(options) {
            let checks = route_checks(Some(route));
            // The binder's messages, then what Core's start-up printed after
            // them (`Startup::startup` holds both, as plain text).
            let mut output = prepared.model.output.clone();
            let binder = output
                .iter()
                .filter(|m| matches!(m, dive_model::Message::Print(_)))
                .count();
            output.extend(
                prepared.start.output[binder.min(prepared.start.output.len())..]
                    .iter()
                    .cloned()
                    .map(dive_model::Message::Print),
            );
            return (
                CoreOutcome::TemporalFailure(Box::new(crate::temporal::core_startup_stop(
                    verdict,
                    started,
                    checks,
                    prepared.model.symmetry_liveness().clone(),
                    output,
                ))),
                run,
            );
        }
        let outcome = temporal_on_stack(
            ir,
            config,
            options,
            (profile_tlc, core_opts),
            prepared,
            route,
            &mut run,
        );
        return match outcome {
            CoreOutcome::Checked(r) => (finish(*r), run),
            t @ (CoreOutcome::Temporal(_) | CoreOutcome::TemporalFailure(_)) => (t, run),
        };
    }
    let view_capture = view_safety_capture(
        ir,
        config,
        options,
        &prepared,
        distributed.is_none() && sample.is_none() && debugger.is_none(),
    );
    let Prepared {
        model,
        host,
        start,
        mut store,
        plan,
        compile_time,
        assumption_interrupted: _,
    } = prepared;
    // A distributed run's worker identity, and its refusals (state-variable
    // arity, source admission, local Java classes), hold at any budget, so
    // they precede the start-up stop (#973).
    let identity = match &distributed {
        Some((_, config_hash)) => {
            match crate::core_worker::identity(ir, config, options, config_hash, core_opts) {
                Ok(identity) => Some(identity),
                Err(verdict) => return (finish(result(verdict, options, ir)), run),
            }
        }
        None => None,
    };
    if let Some(verdict) = startup_stop(options) {
        // The start-up output and symmetry diagnostics are retained, as a
        // stop in the search retains them.
        let Startup {
            mut sym,
            output: startup,
            mut warnings,
        } = start;
        let mut stopped = result(verdict, options, ir);
        stopped.warnings.append(&mut warnings);
        sym.report(&mut stopped);
        stopped.output = startup;
        return (finish(stopped), run);
    }
    // The armed budget (time and memory, ADR 0107) is polled once per
    // expanded state and per initial state; `--max-states` and `--max-depth` are admission limits.
    let budget = &options.budget;
    // Every observable result is the one-worker result
    // (`docs/developer/core/07-engine.md` §3), in both profiles: under
    // TLC's string order the table is sealed, so no worker creates a token.
    let workers = if let Some((remote, _)) = &distributed {
        remote.workers.len()
    } else if options.seen_disk.as_ref().is_some_and(|s| !s.partitioned)
        || options.sequential
        || debugger.is_some()
    {
        1
    } else {
        options.workers.max(1)
    };
    let poll = || !matches!(budget.poll(), Ok(None));
    let explore_started = Instant::now();
    let sample = sample.map(|states| dive_explore::sample::Sample {
        seed: options.seed.cast_unsigned(),
        states,
    });
    let coordinator = if let (Some((remote, _)), Some(identity)) = (&distributed, &identity) {
        match dive_explore::distributed::Coordinator::new((*remote).clone(), identity, &store) {
            Ok(coordinator) => Some(coordinator),
            Err(error) => {
                return (
                    finish(result(
                        Verdict::ResourceLimit {
                            message: error.message().into(),
                        },
                        options,
                        ir,
                    )),
                    run,
                );
            }
        }
    } else {
        None
    };
    let explore_config = dive_explore::Config {
        opts: core_opts,
        max_states: options.max_states,
        max_depth: options.max_depth,
        workers,
        warn: options.eval.warnings,
        sample,
    };
    let default_compact = (options.store_compact_bytes.is_none()
        && options.store == dive_store::StoreMode::Fingerprint
        && sample.is_none()
        && debugger.is_none()
        && coordinator.is_none()
        && !plan.effects.any
        && model.implied_temporals.is_empty()
        && !view_capture
        && options.frontier_memory_bytes.is_none()
        && options.frontier_directory.is_none()
        && options.candidate_memory_bytes.is_none()
        && options.candidate_directory.is_none()
        && options.predecessor_memory_bytes.is_none()
        && options.predecessor_directory.is_none()
        && options.seen_disk.is_none())
    .then_some(DEFAULT_STORE_COMPACT_BYTES)
    .or(options.independent_frontier.then_some(64 << 20));
    let storage = dive_explore::storage::Storage {
        exact: options.store == dive_store::StoreMode::Exact,
        initial_states: dive_explore::storage::InitialStates::All,
        predecessor_memory_bytes: options.predecessor_memory_bytes,
        predecessor_directory: options.predecessor_directory.clone(),
        frontier_memory_bytes: options.frontier_memory_bytes,
        independent_frontier: options.independent_frontier,
        frontier_directory: options.frontier_directory.clone(),
        candidate_memory_bytes: options.candidate_memory_bytes,
        candidate_directory: options.candidate_directory.clone(),
        store_compact_bytes: options.store_compact_bytes.or(default_compact),
        store_compact_default: options.store_compact_bytes.is_none() && default_compact.is_some(),
        seen_disk: options
            .seen_disk
            .as_ref()
            .map(|options| dive_explore::storage::DiskOptions {
                partitioned: options.partitioned,
                limits: options.limits,
                directory: options.directory.clone(),
            }),
    };
    // The VIEW certificate reads the classes of this graph.
    let mut capture = if view_capture {
        match NativeSink::new(
            &model,
            Arc::clone(&store),
            crate::temporal::core_file_configuration().limits.capture,
            options,
            None,
        ) {
            Ok(mut sink) => {
                if storage.exact {
                    sink.use_exact_identities();
                }
                Some(crate::core_view::ViewCapture::new(sink))
            }
            Err(verdict) => return (finish(result(verdict, options, ir)), run),
        }
    } else {
        None
    };
    run.searched = true;
    let mut out = if let Some(sink) = capture.as_mut() {
        dive_explore::explore_with_storage(
            &plan,
            &store,
            explore_config,
            &poll,
            Some(sink),
            Some(&search_work_control(budget)),
            &storage,
        )
    } else if let Some(coordinator) = &coordinator {
        dive_explore::explore_distributed(
            &plan,
            &store,
            explore_config,
            &poll,
            Some(&search_work_control(budget)),
            &storage,
            coordinator,
        )
    } else {
        dive_explore::explore_owned(
            &plan,
            &mut store,
            explore_config,
            &poll,
            Some(&search_work_control(budget)),
            &storage,
            None,
            None,
        )
    };
    if let Some(sample) = sample {
        run.sample = crate::core_sample::compare(
            (&model, &host),
            &plan,
            &store,
            core_opts,
            options.eval.warnings,
            sample,
            &out.sampled,
        );
    }
    run.metrics = metrics_json(&plan, &out.metrics, compile_time);
    if let Some(Err(reason)) = &out.metrics.orbit_census {
        run.metrics["orbit_census"] = json!({"status": "unavailable", "reason": reason});
    } else if out.verdict == dive_explore::Verdict::Success
        && out.stats.left_on_queue == 0
        && let Some(Ok(census)) = &out.metrics.orbit_census
        && census.sizes.values().sum::<u64>() == out.stats.distinct
    {
        let labeled: u128 = census
            .sizes
            .iter()
            .map(|(&size, &n)| u128::from(size) * u128::from(n))
            .sum();
        run.metrics["orbit_census"] = json!({
            "representatives": out.stats.distinct,
            "orbit_sizes": census.sizes,
            "labeled_orbit_union": labeled.to_string(),
            "weighted_generated": (census.successors + u128::from(out.stats.initial_generated)).to_string(),
            "scope": "full orbits of retained mathematical states; reachable labeled count requires equivariance of Init, Next and constraints; generated count also requires equivariant successor multiplicities"
        });
    }
    let search = Search {
        ir,
        config,
        options,
        profile_tlc,
        workers,
        explore_started,
    };
    let disk_usage = out.metrics.storage.seen.clone();
    let observed_stats = out.stats;
    let mut observed_output = start.output.clone();
    observed_output.extend(out.printed.iter().cloned());
    let disk_print_replay =
        disk_usage.is_some() && out.replayed.is_some() && !observed_output.is_empty();
    // The capture stops the search only at the run budget, which the
    // ordinary budget report then reads.
    let mut captured = match capture.map(crate::core_view::ViewCapture::finish) {
        Some(Err(_)) if out.verdict == dive_explore::Verdict::GraphStop => {
            out.verdict = dive_explore::Verdict::Budget;
            None
        }
        Some(Ok(captured)) => captured,
        Some(Err(_)) | None => None,
    };
    // D-066 discards the diagnostic output of symbolic checks. The
    // ordinary Core route still refuses unverifiable printing order.
    // Leave all actual evaluations and error endpoints intact for replay.
    if silent_assertion
        && plan.effects.prints
        && !plan.effects.draws
        && !plan.effects.registers
        && !plan.effects.level
    {
        out.printed.clear();
    }
    let mut r = safety_result(&search, &model, &store, &plan, start, out);
    if let Some(refused) = uncertified_view_safety(
        &model,
        &r.verdict,
        options,
        captured.as_mut().map(|(graph, values)| (&*graph, values)),
    ) {
        r.verdict = refused;
    }
    drop(captured);
    if let Some(coordinator) = coordinator {
        let facts = coordinator.usage();
        r.workers.used = facts.workers.len();
        r.workers.reason=Some("authenticated remote Core source evaluation with coordinator-owned ordered commit; Init and selected-word/diagnostic replay remain local".into());
    }
    if let Some(usage) = disk_usage {
        r.seen = Some(native_seen_usage(&usage));
        let creation_failed = usage
            .first_failure
            .as_ref()
            .is_some_and(|failure| failure.phase == "Creation");
        if !options.seen_disk.as_ref().is_some_and(|s| s.partitioned) {
            r.workers.used = usize::from(!creation_failed);
            r.workers.reason = Some("fallible Core disk membership executes inline; the requested worker width is retained separately".into());
        } else if creation_failed {
            r.workers.used = 0;
        } else if options.sequential {
            r.workers.used = 1;
            r.workers.sequential = true;
            r.workers.reason = Some("--sequential requested inline ordered admission".into());
        }
        if r.stats.is_none() && !creation_failed {
            r.stats = Some(dive_runtime::Stats {
                generated: observed_stats.generated,
                distinct: observed_stats.distinct,
                left_on_queue: observed_stats.left_on_queue,
                depth: observed_stats.depth,
                initial_generated: observed_stats.initial_generated,
            });
        }
        if r.output.is_empty() {
            r.output = observed_output;
        }
        if disk_print_replay && usage.first_failure.is_none() {
            r.verdict =
                unsupported("Core disk invariant-error replay after actual Print/PrintT execution");
            r.counterexample = None;
            r.diagnostic_witness = None;
        }
        if let Some(event) = usage.deciding_event_before_failure {
            r.notes.push(format!("Core disk storage failed after the search had ended with: {event}. It supplies no certified model verdict."));
        }
    }
    (finish(r), run)
}

pub(crate) fn native_seen_usage(
    usage: &dive_explore::storage::DiskUsage,
) -> dive_runtime::SeenUsage {
    use dive_runtime::SeenPhase;
    dive_runtime::SeenUsage {
        audited_fingerprint_gap: usage.audited_fingerprint_gap,
        limits: usage.limits,
        admitted_keys: usage.admitted_keys,
        before_cleanup: usage.before_cleanup,
        after_cleanup: usage.after_cleanup,
        first_failure: usage
            .first_failure
            .as_ref()
            .map(|failure| dive_runtime::SeenFailure {
                phase: match failure.phase {
                    "Creation" => SeenPhase::Creation,
                    "Insertion" | "RecoveryInsertion" => SeenPhase::Insertion,
                    "AdmissionMembership" => SeenPhase::AdmissionMembership,
                    "ReplayMembership" => SeenPhase::ReplayMembership,
                    "ReplayInsertion" => SeenPhase::ReplayInsertion,
                    _ => SeenPhase::Cleanup,
                },
                error: failure.error.clone(),
                generated: (!matches!(failure.phase, "Creation" | "Cleanup"))
                    .then_some(failure.generated),
                predecessor: failure.predecessor,
                successor_ordinal: (!matches!(failure.phase, "Creation" | "Cleanup"))
                    .then_some(failure.successor_ordinal),
            }),
        deciding_event_before_failure: match &usage.deciding_event_before_failure {
            Some(dive_explore::Verdict::Success) => Some(Verdict::Success),
            Some(dive_explore::Verdict::InvariantViolated { property, initial }) => {
                Some(Verdict::InvariantViolated {
                    property: property.clone(),
                    initial: *initial,
                })
            }
            Some(dive_explore::Verdict::Deadlock) => Some(Verdict::Deadlock),
            _ => None,
        },
        replay: None,
    }
}

/// Runs the temporal route on a thread with the evaluator's stack.
fn temporal_on_stack(
    ir: &Arc<Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    (profile_tlc, core_opts): (bool, dive_core::Opts),
    prepared: Prepared,
    route: crate::core_temporal::Route,
    run: &mut CoreRun,
) -> CoreOutcome {
    let joined = std::thread::scope(|scope| {
        dive_core::spawn_worker(scope, || {
            crate::core_temporal::check(
                ir,
                config,
                options,
                (profile_tlc, core_opts),
                prepared,
                route,
                run,
            )
        })
        .map(std::thread::ScopedJoinHandle::join)
    });
    match joined {
        Ok(Ok(outcome)) => outcome,
        Ok(Err(_)) => CoreOutcome::Checked(Box::new(result(
            Verdict::InternalError {
                message: "the core temporal thread panicked".into(),
            },
            options,
            ir,
        ))),
        // The system refuses a thread when its stack does not fit in the
        // memory that is left.
        Err(e) => CoreOutcome::Checked(Box::new(result(
            Verdict::ResourceLimit {
                message: format!("the system did not start the core temporal thread: {e}"),
            },
            options,
            ir,
        ))),
    }
}

fn trace_error(message: impl std::fmt::Display) -> Verdict {
    Verdict::InternalError {
        message: format!("core trace reconstruction: {message}"),
    }
}

fn trace_checkpoint(budget: &dive_runtime::budget::Budget) -> Result<(), Verdict> {
    match budget.poll() {
        Ok(Some(exhausted)) => Err(Verdict::Stopped(Box::new(
            exhausted.during(dive_runtime::budget::Phase::Trace),
        ))),
        Err(error) => Err(Verdict::BudgetMeasurement { error }),
        Ok(None) => Ok(()),
    }
}

/// The counterexample of a core run, as a `dive_runtime` counterexample, so
/// that the report and its `dive-trace` document are built the same way.
pub(crate) fn counterexample(
    model: &dive_model::Model,
    store: &Arc<dive_core::Store>,
    trace: &[dive_explore::TraceState],
    budget: &dive_runtime::budget::Budget,
) -> Result<dive_runtime::Counterexample, Verdict> {
    trace_checkpoint(budget)?;
    let ctx = model.evaluator.options().ctx;
    let mut heap = dive_core::Heap::new(Arc::clone(store), false, false);
    let mut states = Vec::with_capacity(trace.len());
    for t in trace {
        trace_checkpoint(budget)?;
        let mut values = Vec::with_capacity(t.values.len());
        let mut partial = Vec::with_capacity(t.values.len());
        for &h in &t.values {
            partial.push(if h.is_empty() {
                None
            } else {
                Some(to_value(&mut heap, model, h, ctx).map_err(trace_error)?)
            });
        }
        // Keep display text and partial bindings separate from complete rows.
        let incomplete = partial.iter().any(Option::is_none);
        let text = if incomplete {
            Some(crate::core_ending::state_text(model, &partial))
        } else {
            values.extend(partial.iter().flatten().cloned());
            None
        };
        let draws = t
            .draws
            .iter()
            .map(|&h| to_value(&mut heap, model, h, ctx).map_err(trace_error))
            .collect::<Result<Vec<_>, _>>()?;
        let (label, action) = match t.action {
            None => ("<Initial predicate>".to_owned(), None),
            Some(i) => {
                let a = model
                    .actions
                    .get(i)
                    .ok_or_else(|| trace_error(format!("trace action {i} out of range")))?;
                (a.label().to_owned(), action_name(model, a))
            }
        };
        states.push(dive_runtime::TraceState {
            label,
            action,
            values,
            text,
            partial: if incomplete {
                t.action.and_then(|i| model.actions.get(i)).map(|action| {
                    dive_runtime::PartialState {
                        values: partial,
                        expression: action.expr(),
                    }
                })
            } else {
                None
            },
            draws,
        });
    }
    Ok(dive_runtime::Counterexample {
        states,
        ending_draws: Vec::new(),
        violates: None,
    })
}

/// The action's name in traces.
pub(crate) fn action_name(
    model: &dive_model::Model,
    a: &dive_eval::next::Action,
) -> Option<String> {
    use dive_ir::actions::ActionName;
    match a.name() {
        ActionName::Def(d) => Some(model.ir.def(d).name.clone()),
        ActionName::Std(op) => Some(op.name().to_owned()),
        ActionName::Builtin(name) => Some(name.to_owned()),
        ActionName::Unnamed => None,
    }
}

/// Converts a persistent handle to a `dive_value::Value` (the reverse of the
/// binder boundary, `dive_core::convert`), for reports and validation.
pub(crate) fn to_value(
    heap: &mut dive_core::Heap,
    model: &dive_model::Model,
    h: dive_core::Handle,
    ctx: dive_value::Ctx,
) -> Result<Value, String> {
    dive_core::print::to_value(
        heap,
        &model.names,
        h,
        ctx,
        dive_core::print::Conversion::Report,
    )
}

pub(crate) fn metrics_json(
    plan: &dive_core::Plan,
    m: &dive_explore::Metrics,
    compile_time: std::time::Duration,
) -> Json {
    let memo: Vec<Json> = m
        .memo
        .iter()
        .filter(|(_, s)| s.lookups > 0 || s.bypass > 0)
        .map(|(n, s)| json!({"site": n, "lookups": s.lookups, "hits": s.hits, "bypass": s.bypass, "off": s.off}))
        .collect();
    let mut report = json!({
        "compile_ms": compile_time.as_secs_f64() * 1e3,
        "distributed":m.distributed,
        "explore_ms": m.explore_time.as_secs_f64() * 1e3,
        "expand_ms": m.expand_time.as_secs_f64() * 1e3,
        "commit_ms": m.commit_time.as_secs_f64() * 1e3,
        "plan": {
            "nodes": plan.stats.nodes, "generator_nodes": plan.stats.gnodes,
            "inlined": plan.stats.inlined, "aliased_args": plan.stats.aliased,
            "thunk_args": plan.stats.thunks, "by_name": plan.stats.by_name,
            "folded": plan.stats.folded, "fold_abandoned": plan.stats.fold_abandoned,
            "fold_skipped": plan.stats.fold_skipped, "fold_fuel": plan.stats.fold_fuel,
            "fold_ms": std::time::Duration::from_nanos(plan.stats.fold_nanos).as_secs_f64() * 1e3, "cached_defs": plan.stats.cached_defs, "speculative": plan.stats.speculative, "beta": plan.stats.beta, "substituted": plan.stats.substituted, "memo_sites": plan.code.sites.len(),
            "startup_values": plan.stats.startup_values, "startup_ms": std::time::Duration::from_nanos(plan.stats.startup_nanos).as_secs_f64() * 1e3, "startup_call_hits": plan.stats.startup_call_hits, "startup_fallbacks": plan.stats.startup_fallbacks,
            "startup_left": plan.stats.startup_left, "startup_left_built": plan.code.kept_built(),
        },
        "probed": m.probed,
        "discarded_before_intern": m.discarded_before_intern,
        "candidate_storage": {
            "memory_bytes_per_worker": m.storage.candidates.memory_bytes_per_worker,
            "scope": "encoded occurrence/DAG queues; active Arena roots, per-record codec scratch, names, other caches, accepted Store and total RSS excluded",
            "max_record_bytes": dive_store::spill::MAX_RECORD_BYTES,
            "identity_close_entries_limit": dive_core::heap::MAX_LOCAL_CLOSE_ENTRIES,
            "identity_close_scratch_bytes_limit": dive_core::heap::MAX_LOCAL_CLOSE_SCRATCH_BYTES,
            "peak_retained_bytes": m.storage.candidates.peak_retained_bytes,
            "retained_bytes": m.storage.candidates.retained_bytes,
            "committed_spill_bytes": m.storage.candidates.spilled_bytes,
            "write_accounting_complete": m.storage.candidates.failures.is_empty(),
            "failures": m.storage.candidates.failures,
            "search_event_before_storage_failure": m.storage.candidates.deciding_event_before_failure,
        },
        "store_reclamation": {
            "failures": m.storage.reclamation.failures,
            "trigger_bytes": m.storage.reclamation.trigger_bytes,
            "trigger_source": m.storage.reclamation.trigger_bytes.map(|_| if m.storage.reclamation.default_trigger { "default" } else { "requested" }),
            "skipped": m.storage.reclamation.skipped,
            "scope": if m.storage.reclamation.between_waves {
                "measured Store trigger between committed waves and levels. Only partial chunk roots, permanent startup and names need remapping. Total RSS and disk are outside the trigger"
            } else { "completed-level measured Store trigger; live frontier, permanent startup and names are retained; not a hard cap or total RSS bound" },
            "collections": m.storage.reclamation.collections,
            "reclaimed_nodes": m.storage.reclamation.reclaimed_nodes,
            "peak_before_bytes_lower_bound": m.storage.reclamation.peak_before_bytes,
            "peak_after_bytes_lower_bound": m.storage.reclamation.peak_after_bytes,
            "peak_after_nodes": m.storage.reclamation.peak_after_nodes,
        },
        "exact_states": m.storage.exact_states,
        "conjuncts": {"total": m.conjuncts_total, "parent_skipped": m.conjuncts_skipped},
        "store": {
            "hits": m.store.hits, "misses": m.store.misses, "nodes": m.store.nodes, "handles": m.store.handles,
            "memory": {
                "known_retained_bytes_lower_bound": m.store_memory.known_retained_bytes(),
                "accounting_complete": false,
                "fixed_bytes": m.store_memory.fixed_bytes,
                "slab_bytes": m.store_memory.slab_bytes,
                "boxed_payload_bytes": m.store_memory.boxed_payload_bytes,
                "current_table_bytes": m.store_memory.current_table_bytes,
                "retired_table_bytes": m.store_memory.retired_table_bytes,
                "retired_tables": m.store_memory.retired_tables,
                "retirement_tracking_bytes": m.store_memory.retirement_tracking_bytes,
                "rehash_scratch_bytes_cumulative": m.store_memory.rehash_scratch_bytes,
                "largest_individual_rehash_scratch_bytes": m.store_memory.largest_rehash_scratch_bytes,
                "strings": {
                    "unique_payload_bytes": m.store_memory.strings.payload_bytes,
                    "text_slots_bytes": m.store_memory.strings.text_slots_bytes,
                    "index_entries_bytes_lower_bound": m.store_memory.strings.index_entries_bytes,
                    "index_capacity": m.store_memory.strings.index_capacity,
                    "count": m.store_memory.strings.strings,
                },
                "external_shared_owners": {
                    "printer_names": m.store_memory.has_printer,
                    "random_streams": m.store_memory.has_draws,
                    "registers": m.store_memory.has_registers,
                },
                "scope": "requested persistent-store component storage before explorer worker teardown; lower bound, not RSS or peak; excludes allocator and Arc metadata, opaque string-index bucket overhead/spare capacity, external shared objects, worker arenas/caches, graph buffers and in-progress growth; rehash scratch fields are allocation traffic and largest individual temporary, not retained or concurrent peak bytes",
            },
        },
        "arena_peak": {"nodes": m.arena_peak.0, "handles": m.arena_peak.1},
        "thunks": {"forced": m.thunks.0, "cached": m.thunks.1},
        "memo": memo,
    });
    if let Some(property) = &m.storage.candidates.deciding_property_before_failure {
        report["candidate_storage"]["search_property_before_storage_failure"] = json!(property);
    }
    if let Some(shape) = m.action_index_shape {
        report["action_schedule"] = json!({"slots": m.action_slots,
            "candidates": m.action_candidates, "shape": shape});
    }
    if let Some(roots) = &m.initial_roots {
        report["initial_roots"] = json!(roots);
    }
    if m.initial_workers > 0 {
        report["parallel_init_workers"] = json!(m.initial_workers);
    }
    report
}

/// Existing armed budget shared by history work; reporting keeps the actual
/// Search/Capture owner at the ordinary explorer/temporal boundaries.
pub(crate) fn search_work_control(
    budget: &dive_runtime::budget::Budget,
) -> Arc<dyn dive_core::eval::WorkControl> {
    #[derive(Debug)]
    struct Control(dive_runtime::budget::Budget);
    impl dive_core::eval::WorkControl for Control {
        fn proceed(&self) -> bool {
            matches!(self.0.poll(), Ok(None))
        }
        fn initial_states_done(&self) {
            self.0
                .release_held_time(dive_runtime::budget::HoldPoint::Expansion);
        }
    }
    Arc::new(Control(budget.clone()))
}

#[cfg(test)]
#[path = "core_engine_budget_tests.rs"]
mod budget_tests;
