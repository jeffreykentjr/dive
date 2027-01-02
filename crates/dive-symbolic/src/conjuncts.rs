//! The conjuncts of an invariant, kept apart where their diagram is large.
//!
//! An invariant over many pairs of processes is a small diagram for each pair
//! and can be an exponentially larger one for all of them. A search that reads
//! an invariant on one row at a time needs only the small ones: the invariant
//! holds where each of them holds.

#![allow(
    clippy::mutable_key_type,
    reason = "a diagram handle hashes by its node, which never changes; the interior mutability is the manager's root table"
)]

use std::cmp::Ordering;
use std::collections::HashSet;

use dive_bdd::BddNode;
use dive_ir::{DefId, Expr, ExprId, JunctionKind, OpRef, QuantKind};

use crate::bdd::Bdd;
use crate::dialect::{self, Binder};
use crate::error::Error;
use crate::eval::{self, comprehension, core};
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;

/// The nodes up to which neighboring conjuncts share one diagram. A row reads
/// one path of each, so few large ones are searched faster than many small.
const JOINED_NODES: usize = 1 << 14;

/// The most pairs of nodes a conjunction may read to join two diagrams. It
/// can need one for each node of the one with each of the other, and is built
/// before it is known to be too large.
const JOINED_PAIRS: usize = 1 << 18;

/// One part of an invariant.
#[derive(Clone)]
pub(crate) struct Step {
    /// The states in which reading the part fails, by refusal. They count only
    /// where the parts before this one hold: TLC reads no further.
    pub fails: OrderedMap<String, Bdd>,
    /// Where the part holds, if reading it does not fail.
    pub holds: Bdd,
}

/// An invariant as its conjuncts.
#[derive(Clone, Default)]
pub(crate) struct Parts {
    /// The conjuncts, neighbors joined, in the order TLC reads them.
    pub steps: Vec<Step>,
    /// Where each conjunct holds, before any are joined. A permutation of
    /// model values takes one conjunct to another, not one join to another.
    pub conjuncts: Vec<Bdd>,
}

/// The parts of the invariant `expr` in the order TLC reads them: one unless
/// its diagram would have more than [`JOINED_NODES`] nodes. The invariant
/// holds where every part does. `None` when a conjunct is refused on its own;
/// the invariant is then read whole, each conjunct only where the earlier
/// ones hold.
///
/// # Errors
///
/// A stop.
pub(crate) fn read(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Parts>, Error> {
    let mut parts = Parts::default();
    let everywhere = cx.manager.constant(true);
    // Each part takes what its reading recorded.
    let recorded = std::mem::take(&mut cx.model.invariant_partials);
    let checkpoint = comprehension::Checkpoint::new(cx);
    let walked = checkpoint.read(cx, |cx| {
        walk(cx, expr, env, assigned, &everywhere, &mut parts)?;
        add(cx, everywhere.clone(), &mut parts)
    });
    cx.model.invariant_partials = recorded;
    match walked {
        Err(error) if error.is_unsupported() => return Ok(None),
        walked => walked?,
    }
    if parts.steps.is_empty() {
        parts.steps.push(Step {
            fails: OrderedMap::new(),
            holds: everywhere,
        });
    }
    Ok(Some(parts))
}

/// Adds the conjuncts of `expr` where `guard` holds. The evaluation context is
/// already narrowed by `guard`.
fn walk(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
    guard: &Bdd,
    parts: &mut Parts,
) -> Result<(), Error> {
    let ir = cx.ir;
    match &eval::node(ir, expr)?.expr {
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for &item in items {
                cx.nested(|cx| walk(cx, item, env, assigned, guard, parts))?;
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
                by_value: true,
            };
            every(cx, &binder, *body, env, assigned, guard, parts)
        }
        Expr::Let { defs, body } => {
            let scope = comprehension::let_scope(cx, defs, env, assigned)?;
            cx.nested(|cx| walk(cx, *body, &scope, assigned, guard, parts))
        }
        Expr::Implies(premise, conclusion) => {
            let premise = eval::eval(cx, *premise, env, assigned)?;
            let premise = dialect::boolean(cx, &premise)?;
            under(cx, *conclusion, env, assigned, (guard, &premise), parts)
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
            cx.nested(|cx| walk(cx, body, &scope, assigned, guard, parts))
        }
        _ => {
            let term = whole(cx, expr, env, assigned, guard)?;
            add(cx, term, parts)
        }
    }
}

/// Adds the conjuncts of `body` for every binding, in TLC's order where the
/// members show it. Where they do not, a binding whose reading fails can come
/// before any other, so all those states go ahead of the bindings' parts.
fn every(
    cx: &mut Cx<'_>,
    binder: &Binder<'_>,
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
    guard: &Bdd,
    parts: &mut Parts,
) -> Result<(), Error> {
    let (all, ordered) = core::ordered_bindings(cx, binder, env, assigned)?;
    let met = cx.model.partials_met;
    let before = (!ordered).then(|| (parts.clone(), cx.model.invariant_partials.clone()));
    for (bound, scope) in &all {
        under(cx, body, scope, assigned, (guard, bound), parts)?;
    }
    if let Some((earlier, recorded)) = before
        && cx.model.partials_met != met
    {
        *parts = earlier;
        cx.model.invariant_partials = recorded;
        let mut terms = Vec::new();
        for (bound, scope) in &all {
            let guard = cx.manager.and(guard, bound)?;
            if !cx.manager.is_false(&guard) {
                terms.push(ops::narrowed(cx, bound, |cx| {
                    cx.nested(|cx| whole(cx, body, scope, assigned, &guard))
                })?);
            }
        }
        for term in terms {
            add(cx, term, parts)?;
        }
    }
    Ok(())
}

/// Where `expr`, read as one value, holds or `guard` does not.
fn whole(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
    guard: &Bdd,
) -> Result<Bdd, Error> {
    let value = eval::eval(cx, expr, env, assigned)?;
    let holds = dialect::boolean(cx, &value)?;
    let outside = cx.manager.not(guard)?;
    cx.manager.or(&outside, &holds)
}

/// [`walk`] where both guards hold.
fn under(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
    (guard, condition): (&Bdd, &Bdd),
    parts: &mut Parts,
) -> Result<(), Error> {
    let guard = cx.manager.and(guard, condition)?;
    if cx.manager.is_false(&guard) {
        return Ok(());
    }
    ops::narrowed(cx, condition, |cx| {
        cx.nested(|cx| walk(cx, expr, env, assigned, &guard, parts))
    })
}

/// Whether `def` is a definition of the specification that stands for its
/// body: no configured value, no standard operator and no recursion.
fn named(cx: &Cx<'_>, def: DefId) -> bool {
    let definition = cx.ir.def(def);
    definition.std.is_none() && !definition.recursive && !cx.model.overrides.contains_key(&def)
}

/// Adds the part `holds`, which fails where the readings since the part before
/// recorded a failure, to the last part while that stays small.
fn add(cx: &mut Cx<'_>, holds: Bdd, parts: &mut Parts) -> Result<(), Error> {
    let fails = std::mem::take(&mut cx.model.invariant_partials);
    if cx.manager.is_true(&holds) && fails.is_empty() {
        return Ok(());
    }
    parts.conjuncts.push(holds.clone());
    if let Some(last) = parts.steps.last_mut()
        && let Some(both) = join(cx, last, &fails, &holds)?
    {
        *last = both;
        return Ok(());
    }
    parts.steps.push(Step { fails, holds });
    Ok(())
}

/// `last` followed by another part, as one part, if it is small.
fn join(
    cx: &mut Cx<'_>,
    last: &Step,
    fails: &OrderedMap<String, Bdd>,
    holds: &Bdd,
) -> Result<Option<Step>, Error> {
    let Some(both) = small(cx, &last.holds, holds)? else {
        return Ok(None);
    };
    let mut joined = last.fails.clone();
    for (reason, bad) in fails.iter() {
        let Some(mut read) = small(cx, &last.holds, bad)? else {
            return Ok(None);
        };
        if let Some(earlier) = joined.get(reason) {
            // As the complement of a conjunction.
            let (earlier, later) = (cx.manager.not(earlier)?, cx.manager.not(&read)?);
            let Some(neither) = small(cx, &earlier, &later)? else {
                return Ok(None);
            };
            read = cx.manager.not(&neither)?;
        }
        joined.insert(reason.clone(), read);
    }
    Ok(Some(Step {
        fails: joined,
        holds: both,
    }))
}

/// The conjunction of two diagrams, if it is small and cheap to build.
fn small(cx: &mut Cx<'_>, left: &Bdd, right: &Bdd) -> Result<Option<Bdd>, Error> {
    let nodes = cx.manager.dag_size(left)? * cx.manager.dag_size(right)?;
    if nodes > JOINED_PAIRS && !cheap(cx, left, right)? {
        return Ok(None);
    }
    let both = cx.manager.and(left, right)?;
    Ok((cx.manager.dag_size(&both)? <= JOINED_NODES).then_some(both))
}

/// Whether the conjunction of two diagrams reads at most [`JOINED_PAIRS`]
/// pairs of their nodes.
fn cheap(cx: &mut Cx<'_>, left: &Bdd, right: &Bdd) -> Result<bool, Error> {
    let mut read = HashSet::new();
    let mut open = vec![(left.clone(), right.clone())];
    while let Some((left, right)) = open.pop() {
        if left == right || read.contains(&(left.clone(), right.clone())) {
            continue;
        }
        let (
            BddNode::Inner {
                var: first,
                low: left_low,
                high: left_high,
            },
            BddNode::Inner {
                var: second,
                low: right_low,
                high: right_high,
            },
        ) = (cx.manager.node(&left)?, cx.manager.node(&right)?)
        else {
            // One is constant, and so decides or is the other.
            continue;
        };
        if read.len() == JOINED_PAIRS {
            return Ok(false);
        }
        // The diagram with the later variable is the same on both sides.
        let (low, high) = match first.cmp(&second) {
            Ordering::Less => ((left_low, right.clone()), (left_high, right.clone())),
            Ordering::Equal => ((left_low, right_low), (left_high, right_high)),
            Ordering::Greater => ((left.clone(), right_low), (left.clone(), right_high)),
        };
        open.extend([low, high]);
        read.insert((left, right));
    }
    Ok(true)
}
