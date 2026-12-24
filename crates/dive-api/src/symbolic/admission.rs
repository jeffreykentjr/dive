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

/// The step formulas the caller's engine applies.
#[derive(Clone, Copy, Debug, Default)]
pub(in crate::symbolic) struct Steps {
    /// `ACTION_CONSTRAINT`.
    pub constraints: bool,
    /// Action properties, `[][A]_v`.
    pub properties: bool,
}

pub(super) fn check_config(
    cfg: &dive_config::ModelConfig,
    orbits: bool,
    steps: Steps,
) -> Result<(), ExportError> {
    if !cfg.action_constraints.is_empty() && (!steps.constraints || cfg.symmetry.is_some()) {
        return Err(unsupported(
            "ACTION_CONSTRAINT outside an exhaustive symbolic search without symmetry",
        ));
    }
    if (!orbits && !cfg.properties.is_empty() && (!steps.properties || cfg.symmetry.is_some()))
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
    if cfg.constants.iter().any(|entry| {
        !matches!(entry,
        dive_config::ConstantEntry::Assignment { args, module: None, .. } if args.is_empty())
            && !matches!(
                entry,
                dive_config::ConstantEntry::Substitution { module: None, .. }
            )
    }) {
        return Err(unsupported(
            "unsupported scoped or operator constant binding",
        ));
    }
    Ok(())
}

/// Fairness in the behavior specification constrains infinite behaviors
/// only; Core and TLC check invariants and deadlock on the reachable states
/// without it. Any other temporal premise keeps the refusal.
pub(super) fn safety_only(
    ir: &Ir,
    m: &dive_model::Model,
    actions: bool,
) -> Result<(), ExportError> {
    let mut seen = std::collections::HashMap::new();
    if !m
        .temporals
        .iter()
        .all(|t| fairness(ir, t.pred.expr, 0, &mut seen))
        || (!actions && !m.implied_actions.is_empty())
        || !m.implied_inits.is_empty()
        || !m.implied_temporals.is_empty()
    {
        return Err(unsupported("temporal or implied obligations"));
    }
    Ok(())
}
