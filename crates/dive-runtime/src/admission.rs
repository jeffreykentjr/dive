//! Pure admission analysis of a bound model, shared by graph capture and
//! Core. Nothing here evaluates an
//! expression.

use std::sync::Arc;

use dive_config::ModelConfig;
use dive_ir::Ir;
use dive_model::Model;

use crate::CheckOptions;

/// Whether the specification refers to a random operator, so that expanded
/// states need their own random stream.
fn random_op(op: dive_ir::StdOp) -> bool {
    use dive_ir::StdOp;
    matches!(
        op,
        StdOp::TlcRandomElement
            | StdOp::RandomizationRandomSubset
            | StdOp::RandomizationRandomSetOfSubsets
            | StdOp::RandomizationRandomSubsetSet
    )
}

/// Whether a bound model can draw a random value after start-up: whether a
/// definition the model's roles reach (`Init`, the next-state relation and
/// its actions, invariants, constraints, properties, `VIEW`, `ALIAS` and
/// postconditions), or a node that belongs to no definition, can reach a
/// random operator through the definitions it references. A definition no
/// role reaches, such as an unused random helper, is never evaluated after
/// start-up. When a role's scope carries effects, which the walk cannot
/// follow, every definition outside the embedded standard modules counts,
/// used or not. A native definition itself is not a reference: `INSTANCE` of
/// a module that extends `TLC` copies `RandomElement` into the instantiating
/// module without calling it.
///
/// A definition whose value the binder fixed at
/// start-up (a precomputed constant-level definition, or a configured
/// `Op = v` value) is never evaluated again, so neither its body nor what
/// it references can draw. The start-up draws themselves come from the run's
/// reported seed. A configured redirect (`Op <- D`, `C <- D`)
/// evaluates `D`'s body at every use, so it references `D`, and `D` is not
/// fixed ([`dive_eval::Evaluator::startup_fixed`]).
#[must_use]
pub fn uses_random_after_startup(model: &Model) -> bool {
    let ev = &model.evaluator;
    uses_random_except(
        &model.ir,
        role_roots(model),
        |d| ev.startup_fixed(d),
        |d| Some(ev.redirected(d)).filter(|&t| t != d),
        |c| match ev.constant_binding(c) {
            Some(dive_eval::ConstBinding::Def(d)) => Some(ev.redirected(d)),
            _ => None,
        },
    )
}

/// The expressions the model evaluates after start-up: each role's
/// expression and every lazy argument its scope binds, followed into the
/// argument's own scope. `None` when a scope carries effects, an instance
/// substitution or a binding the walk cannot read as an expression, so that
/// the caller counts every definition instead.
fn role_roots(model: &Model) -> Option<Vec<dive_ir::ExprId>> {
    use dive_eval::SlotView;
    use dive_ir::{LocalRef, Slot};
    let ev = &model.evaluator;
    let ir = &model.ir;
    let mut scoped: Vec<(dive_ir::ExprId, dive_eval::Scope)> = Vec::new();
    for init in &model.init {
        scoped.push((init.pred.expr, init.pred.scope.clone()));
    }
    if let Some(next) = &model.next {
        scoped.push((next.expr, next.scope.clone()));
    }
    for named in model
        .invariants
        .iter()
        .chain(&model.implied_inits)
        .chain(&model.implied_actions)
        .chain(&model.temporals)
        .chain(&model.implied_temporals)
        .chain(&model.configured_properties)
        .chain(&model.constraints)
        .chain(&model.action_constraints)
        .chain(model.view.iter())
        .chain(model.alias.as_ref().and_then(|a| a.as_ref().ok()))
        .chain(model.postconditions.as_ref().into_iter().flatten())
    {
        scoped.push((named.pred.expr, named.pred.scope.clone()));
    }
    for action in model.init_actions.iter().chain(&model.actions) {
        scoped.push((action.expr(), action.scope()));
    }
    let widest = ir.defs().iter().map(|d| d.frame.len()).max().unwrap_or(0);
    let mut budget = ROLE_SCOPE_BUDGET;
    let mut roots = Vec::new();
    while let Some((expr, scope)) = scoped.pop() {
        budget = budget.checked_sub(1)?;
        if ev.scope_has_effects(&scope) || scope.has_substitutions() {
            return None;
        }
        roots.push(expr);
        let depth = ir.defs().get(scope.def().index())?.depth;
        for up in 0..=depth.saturating_add(1) {
            for slot in 0..widest {
                let slot = Slot(u32::try_from(slot).ok()?);
                match ev.scope_slot(&scope, LocalRef { up, slot }) {
                    SlotView::Unset
                    | SlotView::Value(_)
                    | SlotView::AnalysisBound
                    | SlotView::AnalysisConstant => {}
                    SlotView::Lazy(expr, scope) => scoped.push((expr, scope)),
                    _ => return None,
                }
            }
        }
    }
    Some(roots)
}

/// How many role and lazy-argument expressions [`role_roots`] follows before
/// it gives up and counts every definition.
const ROLE_SCOPE_BUDGET: usize = 4096;

/// Whether the specification can reach a random operator, treating each
/// definition `fixed` accepts as a value that
/// is never evaluated again, each definition as referencing its `redirect`
/// target, and each constant as referencing its bound definition. With
/// `roots`, only the definitions they reach count; without, every definition
/// outside the embedded standard modules does.
fn uses_random_except(
    ir: &dive_ir::Ir,
    roots: Option<Vec<dive_ir::ExprId>>,
    fixed: impl Fn(dive_ir::DefId) -> bool,
    redirect: impl Fn(dive_ir::DefId) -> Option<dive_ir::DefId>,
    constant: impl Fn(dive_ir::ConstId) -> Option<dive_ir::DefId>,
) -> bool {
    use dive_ir::{Expr, OpRef};
    let defs = ir.defs();
    let ids = || (0..defs.len()).map(|i| u32::try_from(i).map(dive_ir::DefId));
    let fixed: Vec<bool> = ids().map(|d| d.is_ok_and(&fixed)).collect();
    let mut owned = vec![false; ir.nodes().len()];
    // Direct references of each definition's body subtree.
    let mut refs: Vec<Vec<usize>> = Vec::with_capacity(defs.len());
    // Whether a definition's own body calls a random native operator.
    let mut direct = vec![false; defs.len()];
    let natives = native_redirects(ir, &redirect);
    let referenced = |e: &Expr, out: &mut Vec<usize>| -> bool {
        let mut random = false;
        if let Expr::Def(d) = e {
            out.push(d.index());
        }
        // With no instance substitution active, a substituted declaration
        // reads the root module's constant of that declaration.
        let declared = |decl: dive_ir::DeclId| {
            ir.decls()
                .get(decl.index())
                .and_then(|d| d.constant)
                .and_then(&constant)
                .map(dive_ir::DefId::index)
        };
        match e {
            Expr::Const(c) => out.extend(constant(*c).map(dive_ir::DefId::index)),
            Expr::SubstRef { decl, .. } => out.extend(declared(*decl)),
            _ => {}
        }
        for r in e.op_refs() {
            match r {
                OpRef::Std(op) => {
                    random |= random_op(*op);
                    out.extend(natives.get(op).into_iter().flatten().copied());
                }
                OpRef::Def(d) => out.push(d.index()),
                OpRef::Const(c) => out.extend(constant(*c).map(dive_ir::DefId::index)),
                OpRef::Subst(decl) => out.extend(declared(*decl)),
                _ => {}
            }
        }
        random
    };
    for (i, def) in defs.iter().enumerate() {
        let mut out = Vec::new();
        let mut stack = vec![def.body];
        while let Some(e) = stack.pop() {
            let Some(slot) = owned.get_mut(e.index()) else {
                // A malformed reference: keep the conservative answer.
                return true;
            };
            *slot = true;
            let node = ir.node(e);
            direct[i] |= referenced(&node.expr, &mut out);
            stack.extend(node.expr.children());
        }
        // A fixed value's body is owned, but never evaluated again.
        if fixed[i] {
            direct[i] = false;
            out.clear();
        }
        // `Op <- D`: a use of `Op` evaluates `D`.
        if let Ok(d) = u32::try_from(i) {
            out.extend(redirect(dive_ir::DefId(d)).map(dive_ir::DefId::index));
        }
        refs.push(out);
    }
    // Close over references until no definition changes. Natives seed it.
    let mut random: Vec<bool> = defs
        .iter()
        .zip(direct.iter().zip(&fixed))
        .map(|(def, (direct, fixed))| *direct || (!fixed && def.std.is_some_and(random_op)))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for i in 0..defs.len() {
            if !random[i]
                && refs[i]
                    .iter()
                    .any(|&d| random.get(d).copied().unwrap_or(true))
            {
                random[i] = true;
                changed = true;
            }
        }
    }
    let reaches = |out: &[usize]| out.iter().any(|&d| random.get(d).copied().unwrap_or(true));
    let counted: Vec<bool> = match roots {
        Some(roots) => match reached_definitions(ir, roots, &owned, &refs, &fixed, &referenced) {
            Some((_, true)) | None => return true,
            Some((visited, false)) => visited,
        },
        None => defs
            .iter()
            .map(|def| !ir.module(def.module).standard)
            .collect(),
    };
    let user = defs
        .iter()
        .zip(direct.iter().zip(&refs))
        .zip(&counted)
        .any(|((_, (direct, out)), counted)| *counted && (*direct || reaches(out)));
    user || ir.nodes().iter().zip(&owned).any(|(node, owned)| {
        let mut out = Vec::new();
        !owned && (referenced(&node.expr, &mut out) || reaches(&out))
    })
}

/// The targets of each native operator's `Java <- D` redirects: a use of the
/// operator references `D`.
fn native_redirects(
    ir: &dive_ir::Ir,
    redirect: &impl Fn(dive_ir::DefId) -> Option<dive_ir::DefId>,
) -> std::collections::HashMap<dive_ir::StdOp, Vec<usize>> {
    let mut natives: std::collections::HashMap<dive_ir::StdOp, Vec<usize>> =
        std::collections::HashMap::new();
    for (i, def) in ir.defs().iter().enumerate() {
        if let (Some(op), Ok(d)) = (def.std, u32::try_from(i).map(dive_ir::DefId))
            && let Some(target) = redirect(d)
        {
            natives.entry(op).or_default().push(target.index());
        }
    }
    natives
}

/// The definitions reachable from `roots` and from every node that belongs
/// to no definition, and whether a visited node calls a random native
/// operator itself. The walk follows each visited node's references as
/// `referenced` reports them (definitions, constants' bound definitions),
/// the `LET` definitions of each visited node, and, for each reached
/// definition, the references `refs` records for its body (with its
/// redirect) and, unless it is `fixed`, its body. A root that is a
/// definition's body reaches that definition.
/// `None` for a malformed reference.
fn reached_definitions(
    ir: &dive_ir::Ir,
    roots: Vec<dive_ir::ExprId>,
    owned: &[bool],
    refs: &[Vec<usize>],
    fixed: &[bool],
    referenced: &dyn Fn(&dive_ir::Expr, &mut Vec<usize>) -> bool,
) -> Option<(Vec<bool>, bool)> {
    use dive_ir::Expr;
    let defs = ir.defs();
    let mut reached = vec![false; defs.len()];
    let mut seen = vec![false; ir.nodes().len()];
    let mut pending: Vec<usize> = Vec::new();
    let mut exprs = Vec::with_capacity(roots.len());
    for root in roots {
        let owners: Vec<usize> = defs
            .iter()
            .enumerate()
            .filter(|(_, def)| def.body == root)
            .map(|(d, _)| d)
            .collect();
        // A fixed value's body is never evaluated again.
        if !owners
            .iter()
            .any(|&d| fixed.get(d).copied().unwrap_or(false))
        {
            exprs.push(root);
        }
        pending.extend(owners);
    }
    exprs.extend(
        owned
            .iter()
            .enumerate()
            .filter(|(_, owned)| !**owned)
            .filter_map(|(i, _)| u32::try_from(i).ok().map(dive_ir::ExprId)),
    );
    let mut random = false;
    loop {
        while let Some(e) = exprs.pop() {
            let slot = seen.get_mut(e.index())?;
            if *slot {
                continue;
            }
            *slot = true;
            let node = ir.nodes().get(e.index())?;
            random |= referenced(&node.expr, &mut pending);
            if let Expr::Let { defs: local, .. } = &node.expr {
                pending.extend(local.iter().map(|d| d.index()));
            }
            exprs.extend(node.expr.children());
        }
        let Some(d) = pending.pop() else {
            break;
        };
        let def = defs.get(d)?;
        if std::mem::replace(reached.get_mut(d)?, true) {
            continue;
        }
        // A definition's references (constants' bound definitions and its
        // redirect included) and its body.
        pending.extend(refs.get(d)?.iter().copied());
        // A fixed value is never evaluated again.
        if !*fixed.get(d)? {
            exprs.push(def.body);
        }
    }
    Some((reached, random))
}

/// Whether a configured constant binding or redirect of the bound model
/// targets a random native operator.
///
/// A supplied bound model no longer carries its source cfg. Inspect admitted
/// constant bindings and actual redirects without invoking any expression or
/// lazy callback. Unused native imports alone must not refuse pure captures.
///
/// # Errors
/// The model's context or a configured definition is invalid.
pub fn bound_configured_random(model: &Model) -> Result<bool, String> {
    // The shared capture entry admission already verifies full model context.
    // Keep the helper defensive against any future caller as well.
    model
        .evaluator
        .validate_model_context(&model.ir, &model.names)
        .map_err(|e| e.to_string())?;
    let native = |id: dive_ir::DefId| -> Result<bool, String> {
        if model.ir.defs().get(id.index()).is_none() {
            return Err("DIVE-EVAL-C001: invalid configured native definition".into());
        }
        let id = model.evaluator.redirected(id);
        let def = model
            .ir
            .defs()
            .get(id.index())
            .ok_or_else(|| "DIVE-EVAL-C001: invalid redirected native definition".to_owned())?;
        Ok(def.std.is_some_and(random_op))
    };
    for (index, _) in model.ir.consts().iter().enumerate() {
        let index = u32::try_from(index)
            .map_err(|_| "DIVE-EVAL-C005: constant index overflow".to_owned())?;
        if let Some(dive_eval::ConstBinding::Def(id)) =
            model.evaluator.constant_binding(dive_ir::ConstId(index))
            && native(id)?
        {
            return Ok(true);
        }
    }
    for (index, _) in model.ir.defs().iter().enumerate() {
        let index = u32::try_from(index)
            .map_err(|_| "DIVE-EVAL-C005: definition index overflow".to_owned())?;
        let id = dive_ir::DefId(index);
        if model.evaluator.redirected(id) != id && native(id)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether evaluating `model` may have effects beyond computing a value:
/// `Print`, `TLCSet`, a live `TLCGet`, randomness, I/O or checker
/// introspection. Conservative: any definition of a user module counts,
/// whether or not it is reached, and so does a constant or definition the
/// configuration binds to such a standard operator. Caller-supplied predicate
/// and action scopes are checked for actual captured effects as well. Backends
/// that cannot reproduce TLC's evaluation order for effects refuse such models.
#[must_use]
pub fn effectful(model: &dive_model::Model) -> bool {
    use dive_ir::{Effects, StdSupport};
    let ir = &model.ir;
    let forbidden = Effects::IMPURE.union(Effects::LIVE_TLCGET);
    let native = |def: dive_ir::DefId| {
        let def = model.evaluator.redirected(def);
        ir.defs()
            .get(def.index())
            .and_then(|d| d.std)
            .is_some_and(|op| {
                op.impure() || matches!(op.support(), StdSupport::Io | StdSupport::Introspection)
            })
    };
    let user = ir.defs().iter().enumerate().any(|(i, def)| {
        let id = dive_ir::DefId(u32::try_from(i).unwrap_or(u32::MAX));
        (!ir.module(def.module).standard && ir.node(def.body).effects.intersects(forbidden))
            || (model.evaluator.redirected(id) != id && native(id))
    });
    if user || (0..ir.consts().len()).any(|i| {
        let id = dive_ir::ConstId(u32::try_from(i).unwrap_or(u32::MAX));
        matches!(model.evaluator.constant_binding(id), Some(dive_eval::ConstBinding::Def(d)) if native(d))
    }) {
        return true;
    }
    let predicates = model
        .init
        .iter()
        .map(|init| &init.pred)
        .chain(model.next.iter())
        .chain(model.invariants.iter().map(|named| &named.pred))
        .chain(model.implied_inits.iter().map(|named| &named.pred))
        .chain(model.implied_actions.iter().map(|named| &named.pred))
        .chain(model.temporals.iter().map(|named| &named.pred))
        .chain(model.implied_temporals.iter().map(|named| &named.pred))
        .chain(model.configured_properties.iter().map(|named| &named.pred))
        .chain(model.constraints.iter().map(|named| &named.pred))
        .chain(model.action_constraints.iter().map(|named| &named.pred))
        .chain(model.view.iter().map(|named| &named.pred))
        .chain(
            model
                .alias
                .as_ref()
                .and_then(|alias| alias.as_ref().ok())
                .map(|named| &named.pred),
        )
        .chain(
            model
                .postconditions
                .as_ref()
                .into_iter()
                .flatten()
                .map(|named| &named.pred),
        );
    predicates
        .into_iter()
        .any(|pred| model.evaluator.scope_has_effects(&pred.scope))
        || model
            .init_actions
            .iter()
            .chain(&model.actions)
            .any(|action| model.evaluator.scope_has_effects(&action.scope()))
}

/// Why an ordinary request with temporal properties cannot use the temporal
/// route, or `None` when it can. Callers that refuse such a request name this
/// reason, so the user knows which option to drop.
///
/// ```
/// # fn example(ir: &std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig) {
/// let mut opts = dive_runtime::CheckOptions::tlc(0, 0);
/// opts.chaos = Some(0);
/// assert_eq!(
///     dive_runtime::admission::route_exclusion(ir, cfg, &opts),
///     Some("--chaos")
/// );
/// # }
/// ```
#[must_use]
pub fn route_exclusion(
    ir: &Arc<Ir>,
    cfg: &ModelConfig,
    opts: &CheckOptions,
) -> Option<&'static str> {
    let mut baseline = match opts.profile {
        dive_eval::Profile::Dive => CheckOptions::dive(opts.seed),
        dive_eval::Profile::Tlc => CheckOptions::tlc(0, opts.seed),
    };
    // Composition enabled under `--compat=tlc`: TLC's accounting, or the
    // TLA+ meaning the default profile also runs (D-022).
    if opts.profile == dive_eval::Profile::Tlc
        && opts.eval.action_composition != dive_eval::ActionComposition::Off
    {
        baseline.eval.action_composition = opts.eval.action_composition;
    }
    // The seen-state store, fingerprint polynomial, deadlock switch and
    // sequential request are honored by both continuations: the safety engine
    // reads them, and temporal capture retains concrete states with its own
    // deadlock check and worker plan.
    if opts.candidate_memory_bytes.is_some() || opts.candidate_directory.is_some() {
        Some("candidate spill")
    } else if opts.seen_disk.is_some() {
        Some("disk seen-state storage")
    } else if opts.independent_frontier
        || opts.frontier_memory_bytes.is_some()
        || opts.frontier_directory.is_some()
    {
        Some("frontier spill")
    } else if opts.predecessor_memory_bytes.is_some() || opts.predecessor_directory.is_some() {
        Some("predecessor spill")
    } else if opts.eval != baseline.eval {
        Some("evaluation options other than the profile defaults")
    } else if opts.chaos != baseline.chaos {
        Some("--chaos")
    } else if dive_eval::validate_ir(ir).is_err() {
        Some("an IR the evaluator does not accept")
    } else if dive_model::transformed_randomness(ir, cfg).is_some() {
        Some("randomness combined with VIEW or SYMMETRY")
    } else {
        None
    }
}
