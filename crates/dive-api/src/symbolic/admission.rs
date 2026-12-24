//! What a symbolic check admits of a configuration and a model.

use super::{ExportError, unsupported};
use dive_ir::{DefId, ExprId, Ir};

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
    searches: bool,
) -> Result<(), ExportError> {
    if !cfg.action_constraints.is_empty() && (!searches || cfg.symmetry.is_some()) {
        return Err(unsupported(
            "ACTION_CONSTRAINT outside an exhaustive symbolic or symbolic-path search without symmetry",
        ));
    }
    if (!orbits && !cfg.properties.is_empty())
        || cfg.view.is_some()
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

/// Fairness in the behavior specification constrains infinite behaviors
/// only; Core and TLC check invariants and deadlock on the reachable states
/// without it. Any other temporal premise keeps the refusal.
pub(super) fn safety_only(ir: &Ir, m: &dive_model::Model, orbits: bool) -> Result<(), ExportError> {
    let mut seen = std::collections::HashMap::new();
    if !m
        .temporals
        .iter()
        .all(|t| fairness(ir, t.pred.expr, 0, &mut seen))
        || (!orbits && !m.implied_actions.is_empty())
        || !m.implied_inits.is_empty()
        || !m.implied_temporals.is_empty()
    {
        return Err(unsupported("temporal or implied obligations"));
    }
    Ok(())
}
