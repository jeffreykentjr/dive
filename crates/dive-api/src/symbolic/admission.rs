//! What a symbolic check admits of a configuration and a model.

use super::{Applies, ExportError, NamedExpr, Profile, internal, rejected, unsupported};
use dive_ir::{DefId, ExprId, Ir};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

/// The supervisor's private stop flag. Only the supervisor reports why
/// it fired, and it delivers no more rows after setting it.
pub(super) type Cancel<'a> = Option<&'a Arc<AtomicBool>>;

#[derive(Debug)]
struct BindingControl(Arc<AtomicBool>);

impl dive_eval::HostControl for BindingControl {
    fn check(&self) -> Result<(), dive_eval::Interrupted> {
        if self.0.load(Ordering::Relaxed) {
            return Err(dive_eval::Interrupted::new(0));
        }
        Ok(())
    }
}

pub(super) fn bind_reachable(
    ir: Arc<Ir>,
    cfg: &dive_config::ModelConfig,
    binding: &dive_model::BindOptions,
    cancel: Cancel<'_>,
) -> Result<dive_model::Model, ExportError> {
    bind_with_policy(false, ir, cfg, binding, cancel)
}

pub(super) fn bind_with_policy(
    predicates_only: bool,
    ir: Arc<Ir>,
    cfg: &dive_config::ModelConfig,
    binding: &dive_model::BindOptions,
    cancel: Cancel<'_>,
) -> Result<dive_model::Model, ExportError> {
    use dive_model::ControlledBindError;
    let bind = if predicates_only {
        dive_model::bind_reachable_predicates_controlled
    } else {
        dive_model::bind_reachable_controlled
    };
    let Some(flag) = cancel else {
        return bind(ir, cfg, binding, None).map_err(|error| match error {
            ControlledBindError::Binding(failure) => binding_failed(&failure),
            other => internal(format!("binding without a control: {other}")),
        });
    };
    let control = Arc::new(BindingControl(Arc::clone(flag)));
    bind(ir, cfg, binding, Some(control)).map_err(|error| match error {
        ControlledBindError::Binding(failure) => binding_failed(&failure),
        ControlledBindError::Interrupted { .. } if flag.load(Ordering::Relaxed) => {
            super::limit("binding interrupted")
        }
        other => internal(format!("controlled binding: {other}")),
    })
}

fn binding_failed(failure: &dive_model::Failure) -> ExportError {
    super::startup::while_binding(failure).unwrap_or_else(|| rejected(format!("{failure:?}")))
}

/// Whether `e` is a fairness condition: `WF_v(A)` or `SF_v(A)`, under
/// conjunctions, universal quantifiers, labels, instance substitutions and
/// definitions.
///
/// `seen` holds the definitions already decided, so a definition shared by
/// several conjuncts is walked once.
pub(super) fn fairness(
    ir: &Ir,
    e: ExprId,
    depth: usize,
    seen: &mut std::collections::HashMap<DefId, bool>,
) -> bool {
    use dive_ir::{Expr, JunctionKind, OpRef, QuantKind};
    if depth > 64 {
        return false;
    }
    let mut def_body = |d: DefId| {
        if let Some(&known) = seen.get(&d) {
            return known;
        }
        let def = ir.def(d);
        let fair = def.std.is_none() && fairness(ir, def.body, depth + 1, seen);
        seen.insert(d, fair);
        fair
    };
    match ir.expr(e) {
        Expr::Wf { .. } | Expr::Sf { .. } => true,
        Expr::Quant {
            kind: QuantKind::Forall,
            body,
            ..
        }
        | Expr::Label { body, .. }
        | Expr::Subst { body, .. } => fairness(ir, *body, depth + 1, seen),
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => items
            .iter()
            .all(|&item| fairness(ir, item, depth + 1, seen)),
        Expr::Def(d)
        | Expr::Apply {
            callee: OpRef::Def(d),
            ..
        } => def_body(*d),
        _ => false,
    }
}

pub(super) fn check_config(
    cfg: &dive_config::ModelConfig,
    orbits: bool,
    profile: Profile,
    applies: Applies,
) -> Result<(), ExportError> {
    // TLC identifies states by their `VIEW`; the engines identify them by
    // their values, which the TLC profile must not report as TLC's result.
    if cfg.view.is_some() && profile == Profile::Tlc {
        return Err(unsupported("VIEW under --compat=tlc"));
    }
    let reduced = cfg.symmetry.is_some() && !applies.drops_symmetry(cfg);
    if !cfg.action_constraints.is_empty() && (!applies.action_constraints || reduced) {
        return Err(unsupported(
            "ACTION_CONSTRAINT outside an exhaustive symbolic or symbolic-path search without symmetry",
        ));
    }
    if (!orbits && !cfg.properties.is_empty() && (!applies.action_properties || reduced))
        || !cfg.postconditions.is_empty()
        || cfg.periodic.is_some()
        || cfg.rl_reward.is_some()
        || !cfg.possible.is_empty()
    {
        return Err(unsupported(
            "symbolic checking admits safety invariants and deadlock only",
        ));
    }
    // A module-scoped entry binds as TLC binds it; the model records what
    // it redirects or assigns.
    if cfg.constants.iter().any(|entry| {
        matches!(entry, dive_config::ConstantEntry::Assignment { args, .. } if !args.is_empty())
    }) {
        return Err(unsupported("unsupported operator constant binding"));
    }
    Ok(())
}

/// TLC gives `H <- B` the definition `B` itself, not what another entry
/// puts in `B`'s place. Core does the same for a module-scoped substitution
/// of a specification's own operator. Elsewhere it follows the other entry,
/// so such a configuration is refused: a module-scoped value for the target
/// or a module-scoped entry on a standard operator, and a global substitution
/// unless it replaces a constant without parameters.
pub(super) fn check_substitutions(
    cfg: &dive_config::ModelConfig,
    ir: &Ir,
) -> Result<(), ExportError> {
    use dive_config::ConstantEntry::{Assignment, Substitution};
    for entry in &cfg.constants {
        let Substitution { name, target, .. } = entry else {
            continue;
        };
        let constant = ir.consts().iter().any(|&decl| {
            let declared = ir.decl(decl);
            declared.name == name.text && declared.arity == 0
        });
        // A module-scoped substitution of such a target is bound to its uses.
        let separated = ir
            .root_def(&target.text)
            .is_some_and(|d| ir.def(d).std.is_none());
        let configured = cfg.constants.iter().any(|other| {
            if separated
                && matches!(
                    other,
                    Substitution {
                        module: Some(_),
                        ..
                    }
                )
            {
                return false;
            }
            let (configured, module) = match other {
                Assignment { name, module, .. } | Substitution { name, module, .. } => {
                    (name, module)
                }
            };
            !std::ptr::eq(other, entry)
                && configured.text == target.text
                && (module.is_some() || !constant && matches!(other, Substitution { .. }))
        });
        if configured {
            return Err(unsupported(format!(
                "a configuration substitution whose target is itself configured: {} <- {}",
                name.text, target.text
            )));
        }
    }
    Ok(())
}

pub(super) use dive_symbolic::VIEW_OBLIGATION;

impl Applies {
    /// Whether the run searches the states without the `SYMMETRY` of `cfg`
    /// (D-075).
    pub(super) fn drops_symmetry(self, cfg: &dive_config::ModelConfig) -> bool {
        self.unreduced && cfg.symmetry.is_some() && !cfg.properties.is_empty()
    }

    pub(super) fn bind_model(
        self,
        ir: &std::sync::Arc<Ir>,
        cfg: &dive_config::ModelConfig,
        binding: &dive_model::BindOptions,
    ) -> Result<dive_model::Model, Box<dive_model::Failure>> {
        if self.occupancy {
            dive_model::bind_reachable_predicates(ir.clone(), cfg, binding)
        } else {
            dive_model::bind_reachable(ir.clone(), cfg, binding)
        }
    }
}

/// Binds the model, with a `VIEW` that could fail checked on every state.
///
/// TLC evaluates the view on each state it generates, and a view that fails
/// there ends its check in an error. The strategies do not use the view, so
/// one that cannot fail needs nothing: state variables and literals, under
/// tuples, records and definitions without parameters. An exhaustive search
/// (`failing_views`) evaluates any other as one more invariant, which refuses
/// where it has no value; the other strategies do not visit every state, and
/// refuse it. The flag returned says that the last invariant is the view.
pub(super) fn bind_viewing(
    ir: &std::sync::Arc<Ir>,
    cfg: &dive_config::ModelConfig,
    binding: &dive_model::BindOptions,
    applies: Applies,
    cancel: Cancel<'_>,
) -> Result<(dive_model::Model, bool), ExportError> {
    let bind = |cfg: &dive_config::ModelConfig| {
        bind_with_policy(applies.occupancy, ir.clone(), cfg, binding, cancel)
    };
    let m = bind(cfg)?;
    let (Some(view), Some(bound)) = (&cfg.view, &m.view) else {
        return Ok((m, false));
    };
    if total(&m, bound.pred.expr, 0) {
        return Ok((m, false));
    }
    let refused =
        || unsupported("a VIEW that can fail, outside an exhaustive search of one revision");
    if !applies.failing_views {
        return Err(refused());
    }
    // Binding it as an invariant rejects a view with primes or temporal
    // operators.
    let mut checked = cfg.clone();
    checked.invariants.push(view.clone());
    let m = bind(&checked).map_err(|_| unsupported("a VIEW that is not a state function"))?;
    if m.invariants.last().is_none_or(|i| i.name != view.text) {
        return Err(refused());
    }
    Ok((m, true))
}

/// When `viewed`, turns the last invariant, the view as bound, into the
/// obligation that evaluates it.
pub(super) fn view_obligation(
    m: &dive_model::Model,
    ir: std::sync::Arc<Ir>,
    mut invariants: Vec<NamedExpr>,
    viewed: bool,
) -> Result<(std::sync::Arc<Ir>, Vec<NamedExpr>), ExportError> {
    if !viewed {
        return Ok((ir, invariants));
    }
    let view = invariants
        .pop()
        .ok_or_else(|| internal("missing bound VIEW expression"))?;
    // The engines compare tuples of scalars only, so each component is
    // evaluated on its own.
    let mut items = Vec::new();
    components(m, &ir, view.expr, 0, &mut items);
    // Specialization may have eliminated the last partial expression.
    if items.is_empty() {
        return Ok((ir, invariants));
    }
    let (ir, expr) = ir
        .with_self_equalities(&items)
        .ok_or_else(|| internal("cannot construct the VIEW definedness check"))?;
    invariants.push(NamedExpr {
        name: VIEW_OBLIGATION.into(),
        expr,
    });
    Ok((std::sync::Arc::new(ir), invariants))
}

/// The expressions that evaluating `e` evaluates, through tuples, records and
/// definitions without parameters, leaving out variables and literals.
fn components(m: &dive_model::Model, ir: &Ir, e: ExprId, depth: usize, out: &mut Vec<ExprId>) {
    use dive_ir::{Expr, OpRef};
    match ir.expr(e) {
        Expr::Var { primed: false, .. } | Expr::Bool(_) | Expr::Num(_) | Expr::Str(_) => {}
        Expr::Tuple(items) => {
            for &item in items {
                components(m, ir, item, depth + 1, out);
            }
        }
        Expr::Record(fields) => {
            for field in fields {
                components(m, ir, field.value, depth + 1, out);
            }
        }
        Expr::Def(d)
        | Expr::Apply {
            callee: OpRef::Def(d),
            ..
        } if ir.def(*d).params.is_empty() => {
            // The exported IR already contains the redirected body in
            // the original slot. Value assignments live in the evaluator
            // instead, and their original bodies must never be visited.
            let target = m.evaluator.redirected(*d);
            if !m.evaluator.is_value_override(target) {
                let def = ir.def(*d);
                if depth < 64 && def.std.is_none() {
                    components(m, ir, def.body, depth + 1, out);
                } else {
                    out.push(e);
                }
            }
        }
        _ => out.push(e),
    }
}

/// Whether evaluating `e` succeeds in every state.
fn total(m: &dive_model::Model, e: ExprId, depth: usize) -> bool {
    use dive_ir::{Expr, OpRef};
    if depth > 64 {
        return false;
    }
    let definition = |d: DefId| {
        let d = m.evaluator.redirected(d);
        let def = m.ir.def(d);
        m.evaluator.value_override(d).is_some()
            || (def.std.is_none() && def.params.is_empty() && total(m, def.body, depth + 1))
    };
    match m.ir.expr(e) {
        Expr::Var { primed: false, .. } | Expr::Bool(_) | Expr::Num(_) | Expr::Str(_) => true,
        Expr::Tuple(items) => items.iter().all(|&item| total(m, item, depth + 1)),
        Expr::Record(fields) => fields.iter().all(|f| total(m, f.value, depth + 1)),
        Expr::Def(d) => definition(*d),
        Expr::Apply {
            callee: OpRef::Def(d),
            args,
        } if args.is_empty() => definition(*d),
        _ => false,
    }
}

/// Fairness in the behavior specification constrains infinite behaviors
/// only; Core and TLC check invariants and deadlock on the reachable states
/// without it. Any other temporal premise keeps the refusal.
pub(super) fn safety_only(
    ir: &Ir,
    m: &dive_model::Model,
    orbits: bool,
    searches: bool,
    temporal: bool,
) -> Result<(), ExportError> {
    // The orbit prover reads the steps of a property and not its initial
    // predicate, so a document with one would hold vacuously there.
    let (actions, inits) = (orbits || searches, searches && !orbits);
    let mut seen = std::collections::HashMap::new();
    if !m
        .temporals
        .iter()
        .all(|t| fairness(ir, t.pred.expr, 0, &mut seen))
        || (!actions && !m.implied_actions.is_empty())
        || (!inits && !m.implied_inits.is_empty())
        || (!temporal && !m.implied_temporals.is_empty())
    {
        return Err(unsupported("temporal or implied obligations"));
    }
    Ok(())
}

/// Refuses what the binder says it cannot check, except the symmetry the
/// engines read and, for a search with `temporal`, temporal properties.
pub(super) fn check_features(m: &dive_model::Model, temporal: bool) -> Result<(), ExportError> {
    let symmetry_flag = m.symmetry.as_ref().map(|name| format!("SYMMETRY {name}"));
    if let Some(reason) = m.unsupported.iter().find(|reason| {
        Some(&reason.feature) != symmetry_flag.as_ref()
            && !(temporal && reason.kind == dive_model::UnsupportedKind::TemporalProperty)
    }) {
        return Err(unsupported(reason.feature.clone()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Arc, AtomicBool, ExportError, Ordering, bind_reachable};

    #[test]
    fn supervised_binding_polls_without_forcing_unused_constants()
    -> Result<(), Box<dyn std::error::Error>> {
        let source = r"---- MODULE Startup ----
EXTENDS Naturals
VARIABLE x
Unused == {i \in 1..250 : i * i > 11}
Used == {i \in 1..200 : i < 20}
Init == x \in Used
Next == x' = x
====";
        let sema = dive_sema::analyze_source("Startup.tla", source, &dive_sema::Options::default());
        let ir = super::super::lower(&sema)?;
        let cfg = dive_config::parse_with("INIT Init\nNEXT Next\n", dive_config::Options::dive())
            .into_config()
            .ok_or("invalid config")?;
        for options in [
            dive_model::BindOptions::dive(),
            dive_model::BindOptions::tlc(),
        ] {
            let flag = Arc::new(AtomicBool::new(true));
            let stopped = bind_reachable(ir.clone(), &cfg, &options, Some(&flag));
            assert!(
                matches!(stopped, Err(ExportError::Limit { message }) if message == "binding interrupted")
            );
            let stopped = super::bind_with_policy(true, ir.clone(), &cfg, &options, Some(&flag));
            assert!(
                matches!(stopped, Err(ExportError::Limit { message }) if message == "binding interrupted")
            );
            flag.store(false, Ordering::Relaxed);
            let bound = bind_reachable(ir.clone(), &cfg, &options, Some(&flag))?;
            let plain = bind_reachable(ir.clone(), &cfg, &options, None)?;
            assert!(
                plain
                    .unevaluated_constants
                    .iter()
                    .any(|&id| plain.ir.def(id).name == "Unused")
            );
            assert_eq!(plain.unevaluated_constants, bound.unevaluated_constants);
            assert_eq!(plain.output, bound.output);
            let predicates =
                super::bind_with_policy(true, ir.clone(), &cfg, &options, Some(&flag))?;
            assert!(predicates.init_actions.is_empty() && predicates.actions.is_empty());
            assert_eq!(
                predicates.unevaluated_constants,
                bound.unevaluated_constants
            );
            assert_eq!(plain.actions.len(), bound.actions.len());
        }
        Ok(())
    }
}
