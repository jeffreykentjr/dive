//! The state predicates of properties, which the initial states satisfy.
//!
//! TLC takes a property apart. Of `\A k \in S : P /\ Q` it keeps `P` and `Q`
//! for each value of `k`, and the body of a `LET` with its definitions in the
//! context. The engines read an expression without a context, so each part
//! gets its quantifiers and `LET`s back here, once for all values.

use dive_eval::SlotView;
use dive_ir::{DefScope, Expr, ExprId, Ir, JunctionKind, LocalRef, QuantKind, Slot};
use dive_model::{Model, Named, Pred};

use super::{ExportError, internal, unsupported};

/// `roles` with the variables each one has bound written around it in `ir`.
/// A role whose binders are not found stays as it is, and is refused later.
pub(super) fn parts(m: &Model, ir: &mut Ir, roles: &[Named]) -> Result<Vec<Named>, ExportError> {
    let mut out: Vec<Named> = Vec::with_capacity(roles.len());
    let mut written: Vec<(ExprId, &str)> = Vec::new();
    for role in roles {
        let Some(binders) = binders(m, &role.pred)? else {
            out.push(role.clone());
            continue;
        };
        // One part stands for every value of its variables.
        if written.contains(&(role.pred.expr, &role.name)) {
            continue;
        }
        written.push((role.pred.expr, &role.name));
        let mut expr = role.pred.expr;
        for binder in binders.into_iter().rev() {
            let (next, around) = ir
                .with_binder(binder, expr)
                .ok_or_else(|| internal("the binder of a property"))?;
            *ir = next;
            expr = around;
        }
        let scope = m
            .evaluator
            .scope(role.pred.scope.def())
            .map_err(|error| unsupported(error.to_string()))?;
        out.push(Named {
            pred: Pred::new(expr, scope),
            ..role.clone()
        });
    }
    Ok(out)
}

/// The quantifiers and `LET`s around `pred` in its definition, outermost
/// first. `None` when it has no variable bound, or they are not all of them:
/// under an instance, or in a definition that is not at the top level.
fn binders(m: &Model, pred: &Pred) -> Result<Option<Vec<ExprId>>, ExportError> {
    let def = m.ir.def(pred.scope.def());
    if pred.scope.has_substitutions()
        || pred.location != pred.expr
        || !def.params.is_empty()
        || def.scope != DefScope::TopLevel
    {
        return Ok(None);
    }
    let mut bound = false;
    for index in 0..def.frame.len() {
        let slot = Slot(u32::try_from(index).map_err(|e| internal(e.to_string()))?);
        let view = m
            .evaluator
            .scope_slot(&pred.scope, LocalRef { up: 0, slot });
        bound |= !matches!(view, SlotView::Unset);
    }
    Ok(if bound {
        around(&m.ir, def.body, pred.expr)
    } else {
        None
    })
}

/// The binders from `whole` to `part`, through what TLC takes apart.
fn around(ir: &Ir, whole: ExprId, part: ExprId) -> Option<Vec<ExprId>> {
    if whole == part {
        return Some(Vec::new());
    }
    match ir.expr(whole) {
        Expr::Let { body, .. }
        | Expr::Quant {
            kind: QuantKind::Forall,
            body,
            ..
        } => {
            let mut found = around(ir, *body, part)?;
            found.insert(0, whole);
            Some(found)
        }
        Expr::Selected(body) => around(ir, *body, part),
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => items.iter().find_map(|item| around(ir, *item, part)),
        _ => None,
    }
}
