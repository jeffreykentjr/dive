//! Connectivity that follows from the nodes alone. A graph's edge set
//! must be constructible, but these questions never compare two edges.

use dive_ir::{Arg, Expr, ExprId, StdOp};

use super::Taken;
use crate::error::{Error, require};
use crate::eval;
use crate::input::Profile;
use crate::model::{Assigned, Cx, Deferred, Env};
use crate::ops;
use crate::value::Value;

/// Empty graphs are strongly connected. When the node set has at most
/// one element, two nodes are connected exactly when both belong to it.
pub(super) fn std_op(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    if cx.model.doc.profile != Profile::Default || cx.model.deferring != Some(Deferred::Invariants)
    {
        return None;
    }
    let (Arg::Expr { expr: graph, .. }, args) = args.split_last()? else {
        return None;
    };
    let pair = match (op, args) {
        (StdOp::GraphsIsStronglyConnected, []) => None,
        (
            StdOp::GraphsAreConnectedIn | StdOp::UndirectedGraphsAreConnectedIn,
            [Arg::Expr { expr: a, .. }, Arg::Expr { expr: b, .. }],
        ) => Some((*a, *b)),
        _ => return None,
    };
    let Expr::Record(fields) = &eval::node(cx.ir, *graph).ok()?.expr else {
        return None;
    };
    let [a, b] = &fields[..] else {
        return None;
    };
    let (nodes, edges) = match (&*a.name, &*b.name) {
        ("node", "edge") => (a.value, b.value),
        ("edge", "node") => (b.value, a.value),
        _ => return None,
    };
    // Strong connectivity already has an edge-product evaluator. Let it
    // handle computed axes and projections, including a scalar after an
    // empty axis. A raw edge literal still needs no pair comparison here.
    if pair.is_none() && !matches!(eval::node(cx.ir, edges).ok()?.expr, Expr::SetEnum(_)) {
        return None;
    }
    let Expr::SetEnum(items) = &eval::node(cx.ir, nodes).ok()?.expr else {
        return None;
    };
    if !matches!((&items[..], pair), ([], _) | ([_], Some(_))) {
        return None;
    }
    Some(cx.nested(|cx| {
        let endpoints = if let Some((a, b)) = pair {
            Some((
                eval::eval(cx, a, env, assigned)?,
                eval::eval(cx, b, env, assigned)?,
            ))
        } else {
            None
        };
        edge_set(cx, edges, env, assigned)?;
        let domain = eval::eval(cx, nodes, env, assigned)?;
        let Some((a, b)) = endpoints else {
            return Ok(Value::Bool(cx.manager.constant(true)));
        };
        let source = ops::contains(cx, &a, &domain)?;
        if cx.manager.is_false(&source) {
            return Ok(Value::Bool(source));
        }
        let destination = ops::narrowed(cx, &source, |cx| ops::contains(cx, &b, &domain))?;
        Ok(Value::Bool(cx.manager.and(&source, &destination)?))
    }))
}

/// Read every element of a direct edge literal, or every factor of a
/// provably empty product. A failed element is still an evaluation error.
/// The return value says whether this set is empty.
fn edge_set(cx: &mut Cx<'_>, expr: ExprId, env: &Env, assigned: &Assigned) -> Result<bool, Error> {
    cx.nested(|cx| match &eval::node(cx.ir, expr)?.expr {
        Expr::SetEnum(items) => {
            for &item in items {
                let value = eval::eval(cx, item, env, assigned)?;
                require(
                    matches!(value, Value::Bool(_) | Value::Atom(_)),
                    "compound graph edge",
                )?;
            }
            Ok(items.is_empty())
        }
        Expr::Cartesian(factors) => {
            let mut empty = false;
            for &factor in factors {
                empty |= edge_set(cx, factor, env, assigned)?;
            }
            require(empty, "nonempty graph edge product")?;
            Ok(true)
        }
        _ => Err(Error::refusal(
            "graph edge set is not a literal or empty product",
        )),
    })
}
