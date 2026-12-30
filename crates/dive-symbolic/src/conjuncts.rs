//! The conjuncts of an invariant, kept apart where their diagram is large.
//!
//! An invariant over many pairs of processes is a small diagram for each pair
//! and can be an exponentially larger one for all of them. A search that reads
//! an invariant on one row at a time needs only the small ones: the invariant
//! holds where each of them holds.

use dive_ir::{DefId, Expr, ExprId, JunctionKind, OpRef, QuantKind};

use crate::bdd::Bdd;
use crate::dialect::{self, Binder};
use crate::error::Error;
use crate::eval::{self, comprehension, core};
use crate::model::{Assigned, Cx, Env};
use crate::ops;

/// The nodes up to which neighboring conjuncts share one diagram. A row reads
/// one path of each, so few large ones are searched faster than many small.
const JOINED_NODES: usize = 1 << 14;

/// The diagrams that hold together exactly where the invariant `expr` holds:
/// one unless its diagram would have more than [`JOINED_NODES`] nodes. `None`
/// when a conjunct meets a partial operator or is refused. TLC reads a
/// conjunct only where the earlier ones hold, so those invariants are read
/// whole, in that order.
///
/// # Errors
///
/// A stop.
pub(crate) fn read(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Vec<Bdd>>, Error> {
    let checkpoint = comprehension::Checkpoint::new(cx);
    let mut joined = Vec::new();
    let everywhere = cx.manager.constant(true);
    let walked = checkpoint.read(cx, |cx| {
        walk(cx, expr, env, assigned, &everywhere, &mut joined)
    });
    if checkpoint.rewind_if_partial(cx, &walked) {
        return Ok(None);
    }
    match walked {
        Err(error) if error.is_unsupported() => return Ok(None),
        walked => walked?,
    }
    if joined.is_empty() {
        joined.push(everywhere);
    }
    Ok(Some(joined))
}

/// Adds the conjuncts of `expr` where `guard` holds. The evaluation context is
/// already narrowed by `guard`.
fn walk(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
    guard: &Bdd,
    joined: &mut Vec<Bdd>,
) -> Result<(), Error> {
    let ir = cx.ir;
    match &eval::node(ir, expr)?.expr {
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for &item in items {
                cx.nested(|cx| walk(cx, item, env, assigned, guard, joined))?;
            }
            Ok(())
        }
        Expr::Quant {
            kind: QuantKind::Forall,
            bounds,
            body,
        } => {
            let binder = Binder {
                bounds,
                multiple: true,
                known_domains: None,
            };
            dialect::bindings(cx, &binder, env, assigned, &mut |cx, _, bound, scope| {
                under(cx, *body, scope, assigned, (guard, &bound), joined)
            })
        }
        Expr::Implies(premise, conclusion) => {
            let premise = eval::eval(cx, *premise, env, assigned)?;
            let premise = dialect::boolean(cx, &premise)?;
            under(cx, *conclusion, env, assigned, (guard, &premise), joined)
        }
        Expr::Def(def)
        | Expr::Apply {
            callee: OpRef::Def(def),
            ..
        } if named(cx, *def) => {
            let args = match &eval::node(ir, expr)?.expr {
                Expr::Apply { args, .. } => &**args,
                _ => &[],
            };
            let (body, scope) = core::call(cx, *def, args, env, assigned)?;
            cx.nested(|cx| walk(cx, body, &scope, assigned, guard, joined))
        }
        _ => {
            let value = eval::eval(cx, expr, env, assigned)?;
            let holds = dialect::boolean(cx, &value)?;
            let outside = cx.manager.not(guard)?;
            let term = cx.manager.or(&outside, &holds)?;
            join(cx, term, joined)
        }
    }
}

/// [`walk`] where both guards hold.
fn under(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
    (guard, condition): (&Bdd, &Bdd),
    joined: &mut Vec<Bdd>,
) -> Result<(), Error> {
    let guard = cx.manager.and(guard, condition)?;
    if cx.manager.is_false(&guard) {
        return Ok(());
    }
    ops::narrowed(cx, condition, |cx| {
        cx.nested(|cx| walk(cx, expr, env, assigned, &guard, joined))
    })
}

/// Whether `def` is a definition of the specification that stands for its
/// body: no configured value, no standard operator and no recursion.
fn named(cx: &Cx<'_>, def: DefId) -> bool {
    let definition = cx.ir.def(def);
    definition.std.is_none() && !definition.recursive && !cx.model.overrides.contains_key(&def)
}

/// Adds `term` to the last diagram while that stays small.
fn join(cx: &mut Cx<'_>, term: Bdd, joined: &mut Vec<Bdd>) -> Result<(), Error> {
    if cx.manager.is_true(&term) {
        return Ok(());
    }
    if let Some(last) = joined.last_mut() {
        let both = cx.manager.and(last, &term)?;
        if cx.manager.dag_size(&both)? <= JOINED_NODES {
            *last = both;
            return Ok(());
        }
    }
    joined.push(term);
    Ok(())
}
