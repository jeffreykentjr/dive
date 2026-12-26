//! Strong connectivity of a finite directed graph.

use dive_ir::{Arg, Expr, ExprId, StdOp};

use super::Taken;
use crate::bdd::Bdd;
use crate::error::{Error, require_index_permutation};
use crate::eval::{self, core, records};
use crate::model::{Assigned, Cx, Env};
use crate::ops::Comparison;
use crate::pyrepr::Key;
use crate::value::{Members, Value};

pub(super) fn std_op(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    match (op, args) {
        (StdOp::GraphsIsStronglyConnected, [Arg::Expr { expr, .. }]) => {
            Some(strongly_connected(cx, *expr, env, assigned))
        }
        _ => None,
    }
}

fn strongly_connected(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    // Graph conversion can see an empty product before it needs to
    // compare the elements of the other axes. Only handle the two-field
    // literal here so no unrelated record field goes unevaluated.
    let ir = cx.ir;
    if let Expr::Record(fields) = &eval::node(ir, expr)?.expr
        && fields.len() == 2
        && let Some(node) = fields.iter().find(|f| f.name.as_ref() == "node")
        && let Some(edge) = fields.iter().find(|f| f.name.as_ref() == "edge")
    {
        let nodes = eval::eval(cx, node.value, env, assigned)?;
        let edges = edge_set(cx, edge.value, env, assigned)?;
        return connected(cx, &nodes, &edges);
    }
    let Value::Function(record) = eval::eval(cx, expr, env, assigned)? else {
        return Err(Error::refusal("IsStronglyConnected needs a graph record"));
    };
    let field = |name: &str| {
        record
            .0
            .get(&Key::Str(name.to_owned()))
            .ok_or_else(|| Error::refusal(format!("graph has no {name} field")))
    };
    connected(cx, field("node")?, field("edge")?)
}

/// A literal field or a product selected from a LET tuple. Evaluate
/// the other tuple entries in the same lexical scope, including faults.
fn edge_set(cx: &mut Cx<'_>, expr: ExprId, env: &Env, assigned: &Assigned) -> Result<Value, Error> {
    let ir = cx.ir;
    if let Expr::Cartesian(items) = &eval::node(ir, expr)?.expr {
        return edge_product(cx, items, env, assigned);
    }
    if let Expr::FcnApply { fcn, arg } = &eval::node(ir, expr)?.expr
        && let Expr::Local(local) = &eval::node(ir, *fcn)?.expr
        && let Expr::Num(n) = &eval::node(ir, *arg)?.expr
        && let Some(index) = n.parse::<usize>().ok().and_then(|i| i.checked_sub(1))
        && let Some(frame) = env.frame(local.up)
        && !frame.locals.contains_key(&local.slot)
        && let Some(binding) = frame.lazy(local.slot)
        && let Expr::Tuple(entries) = &eval::node(ir, binding.body)?.expr
        && let Some(&selected) = entries.get(index)
        && let Expr::Cartesian(items) = &eval::node(ir, selected)?.expr
    {
        core::read_stale(cx, frame.is_stale(local.slot))?;
        for (i, &other) in entries.iter().enumerate() {
            if i != index {
                eval::eval(cx, other, &binding.env, assigned)?;
            }
        }
        return edge_product(cx, items, &binding.env, assigned);
    }
    eval::eval(cx, expr, env, assigned)
}

/// An empty axis decides conversion. All operand expressions are still
/// evaluated, including those inside set literals and nested products.
fn edge_product(
    cx: &mut Cx<'_>,
    items: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    require_index_permutation(cx.model.doc.symmetry.is_none(), "symmetry on graph edges")?;
    let ir = cx.ir;
    let mut values = Vec::with_capacity(items.len());
    let mut empty = false;
    for &item in items {
        let value = match &eval::node(ir, item)?.expr {
            Expr::SetEnum(entries) => core::literal_members(cx, entries, env, assigned)?.into(),
            Expr::Cartesian(axes) => cx.nested(|cx| edge_product(cx, axes, env, assigned))?,
            _ => eval::eval(cx, item, env, assigned)?,
        };
        if !empty {
            let Value::Members(axis) = &value else {
                return Err(Error::refusal("Cartesian product of a non-set"));
            };
            empty = axis.items.values().all(|when| cx.manager.is_false(when));
        }
        values.push(value);
    }
    if empty {
        return Ok(Members::default().into());
    }
    for value in &values {
        if let Value::Members(axis) = value {
            crate::ops::comparable([axis.items.keys()])?;
        }
    }
    records::cartesian_values(cx, &values)
}

struct Edge {
    from: usize,
    to: usize,
    active: Bdd,
}

fn connected(cx: &mut Cx<'_>, nodes: &Value, edges: &Value) -> Result<Value, Error> {
    let (Value::Members(nodes), Value::Members(edges)) = (nodes, edges) else {
        return Err(Error::refusal("graph nodes and edges must be finite sets"));
    };
    let mut comparable = Comparison::default();
    comparable.admit(nodes.items.keys())?;

    // Each state chooses the first node it contains as root. In the
    // empty graph all nodes are absent and the final test is vacuous.
    let mut roots = Vec::with_capacity(nodes.items.len());
    let mut unseen = cx.manager.constant(true);
    for active in nodes.items.values() {
        roots.push(cx.manager.and(&unseen, active)?);
        let absent = cx.manager.not(active)?;
        unseen = cx.manager.and(&unseen, &absent)?;
    }
    let mut arcs = Vec::new();
    for (edge, active) in edges.items.iter() {
        if edge.is_padding() || cx.manager.is_false(active) {
            continue;
        }
        let Key::Tuple(pair) = edge else {
            return Err(Error::refusal("graph edge is not a tuple"));
        };
        let [from, to] = pair.as_slice() else {
            return Err(Error::refusal("graph edge is not a pair"));
        };
        comparable.admit([from, to])?;
        let (Some(i), Some(j)) = (nodes.items.position(from), nodes.items.position(to)) else {
            continue;
        };
        let mut guard = active.clone();
        for endpoint in [from, to] {
            if let Some(member) = nodes.items.get(endpoint) {
                guard = cx.manager.and(&guard, member)?;
            }
        }
        arcs.push(Edge {
            from: i,
            to: j,
            active: guard,
        });
    }
    let mut forward = roots.clone();
    let mut backward = roots;
    for _ in 1..forward.len() {
        let mut changed = false;
        for edge in &arcs {
            changed |= follow(cx, &mut forward, edge.from, edge.to, &edge.active)?;
            changed |= follow(cx, &mut backward, edge.to, edge.from, &edge.active)?;
        }
        if !changed {
            break;
        }
    }
    let mut result = cx.manager.constant(true);
    for ((active, there), back) in nodes.items.values().zip(forward).zip(backward) {
        let both = cx.manager.and(&there, &back)?;
        let absent = cx.manager.not(active)?;
        let reached = cx.manager.or(&absent, &both)?;
        result = cx.manager.and(&result, &reached)?;
    }
    Ok(Value::Bool(result))
}

/// An active edge can extend every path reaching its source.
fn follow(
    cx: &mut Cx<'_>,
    reached: &mut [Bdd],
    from: usize,
    to: usize,
    active: &Bdd,
) -> Result<bool, Error> {
    let path = cx.manager.and(&reached[from], active)?;
    let more = cx.manager.or(&reached[to], &path)?;
    let changed = more != reached[to];
    reached[to] = more;
    Ok(changed)
}
