//! Paths between the nodes of a finite graph: strong connectivity,
//! `AreConnectedIn` and `ConnectedComponents`.

use dive_ir::{Arg, Expr, ExprId, StdOp};

use super::Taken;
use crate::bdd::Bdd;
use crate::error::{Error, require, require_index_permutation};
use crate::eval::{self, core, records};
use crate::model::{Assigned, Cx, Env};
use crate::ops::{self, Comparison};
use crate::ordered::OrderedMap;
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
        (
            StdOp::GraphsAreConnectedIn | StdOp::UndirectedGraphsAreConnectedIn,
            [
                Arg::Expr { expr: from, .. },
                Arg::Expr { expr: to, .. },
                Arg::Expr { expr: graph, .. },
            ],
        ) => {
            let directed = op == StdOp::GraphsAreConnectedIn;
            Some(cx.nested(|cx| {
                let from = eval::eval(cx, *from, env, assigned)?;
                let to = eval::eval(cx, *to, env, assigned)?;
                let (nodes, edges) = graph_fields(cx, *graph, env, assigned)?;
                let graph = Graph::new(cx, &nodes, &edges, directed)?;
                joined(cx, &from, &to, graph)
            }))
        }
        (StdOp::UndirectedGraphsConnectedComponents, [Arg::Expr { expr, .. }]) => {
            Some(cx.nested(|cx| {
                let (nodes, edges) = graph_fields(cx, *expr, env, assigned)?;
                let graph = Graph::new(cx, &nodes, &edges, false)?;
                components(cx, &graph)
            }))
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
    let (nodes, edges) = graph_fields(cx, expr, env, assigned)?;
    let graph = Graph::new(cx, &nodes, &edges, true)?;
    connected(cx, &graph)
}

/// The node set and the edge set of a graph record.
fn graph_fields(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<(Value, Value), Error> {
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
        return Ok((nodes, edges));
    }
    let Value::Function(record) = eval::eval(cx, expr, env, assigned)? else {
        return Err(Error::refusal("a graph that is not a record"));
    };
    let field = |name: &str| {
        record
            .0
            .get(&Key::Str(name.to_owned()))
            .cloned()
            .ok_or_else(|| Error::refusal(format!("graph has no {name} field")))
    };
    Ok((field("node")?, field("edge")?))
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
            ops::comparable([axis.items.keys()])?;
        }
    }
    records::cartesian_values(cx, &values)
}

struct Edge {
    from: usize,
    to: usize,
    active: Bdd,
}

/// The nodes with the states that have them, and the edges between them,
/// each active where the graph has the edge and both its nodes.
struct Graph {
    nodes: OrderedMap<Key, Bdd>,
    arcs: Vec<Edge>,
    comparable: Comparison,
}

impl Graph {
    /// An undirected edge, a set of one or two nodes, is an arc each way.
    /// An edge with an endpoint outside the graph joins nothing.
    fn new(cx: &mut Cx<'_>, nodes: &Value, edges: &Value, directed: bool) -> Result<Self, Error> {
        let (Value::Members(nodes), Value::Members(edges)) = (nodes, edges) else {
            return Err(Error::refusal("graph nodes and edges must be finite sets"));
        };
        let mut comparable = Comparison::default();
        comparable.admit(nodes.items.keys())?;
        let mut arcs = Vec::new();
        for (edge, active) in edges.items.iter() {
            if edge.is_padding() || cx.manager.is_false(active) {
                continue;
            }
            let (from, to) = match edge {
                Key::Tuple(pair) if directed => match pair.as_slice() {
                    [from, to] => (from, to),
                    _ => return Err(Error::refusal("graph edge is not a pair")),
                },
                Key::Subset(ends) if !directed => match ends.as_slice() {
                    [end] => (end, end),
                    [from, to] => (from, to),
                    _ => {
                        return Err(Error::refusal(
                            "graph edge is not a set of one or two nodes",
                        ));
                    }
                },
                _ if directed => return Err(Error::refusal("graph edge is not a tuple")),
                _ => {
                    return Err(Error::refusal(
                        "graph edge is not a set of one or two nodes",
                    ));
                }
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
            if !directed {
                arcs.push(Edge {
                    from: j,
                    to: i,
                    active: guard.clone(),
                });
            }
            arcs.push(Edge {
                from: i,
                to: j,
                active: guard,
            });
        }
        Ok(Self {
            nodes: nodes.items.clone(),
            arcs,
            comparable,
        })
    }

    /// Where each node is reached from the nodes in `reached`, along the
    /// arcs or, `backward`, against them.
    fn closure(
        &self,
        cx: &mut Cx<'_>,
        mut reached: Vec<Bdd>,
        backward: bool,
    ) -> Result<Vec<Bdd>, Error> {
        for _ in 1..reached.len() {
            let mut changed = false;
            for edge in &self.arcs {
                let (from, to) = if backward {
                    (edge.to, edge.from)
                } else {
                    (edge.from, edge.to)
                };
                changed |= follow(cx, &mut reached, from, to, &edge.active)?;
            }
            if !changed {
                break;
            }
        }
        Ok(reached)
    }
}

fn connected(cx: &mut Cx<'_>, graph: &Graph) -> Result<Value, Error> {
    // Each state chooses the first node it contains as root. In the
    // empty graph all nodes are absent and the final test is vacuous.
    let mut roots = Vec::with_capacity(graph.nodes.len());
    let mut unseen = cx.manager.constant(true);
    for active in graph.nodes.values() {
        roots.push(cx.manager.and(&unseen, active)?);
        let absent = cx.manager.not(active)?;
        unseen = cx.manager.and(&unseen, &absent)?;
    }
    let forward = graph.closure(cx, roots.clone(), false)?;
    let backward = graph.closure(cx, roots, true)?;
    let mut result = cx.manager.constant(true);
    for ((active, there), back) in graph.nodes.values().zip(forward).zip(backward) {
        let both = cx.manager.and(&there, &back)?;
        let absent = cx.manager.not(active)?;
        let reached = cx.manager.or(&absent, &both)?;
        result = cx.manager.and(&result, &reached)?;
    }
    Ok(Value::Bool(result))
}

/// `AreConnectedIn(from, to, graph)`. A node of the graph is connected to
/// itself, and a value that is not one of its nodes to nothing.
fn joined(cx: &mut Cx<'_>, from: &Value, to: &Value, mut graph: Graph) -> Result<Value, Error> {
    let mut comparable = std::mem::take(&mut graph.comparable);
    let starts = endpoint(cx, from, &graph, &mut comparable)?;
    let ends = endpoint(cx, to, &graph, &mut comparable)?;
    let reached = graph.closure(cx, starts, false)?;
    let mut result = cx.manager.constant(false);
    for (there, end) in reached.iter().zip(&ends) {
        let both = cx.manager.and(there, end)?;
        result = cx.manager.or(&result, &both)?;
    }
    Ok(Value::Bool(result))
}

/// Where `value` is each node of the graph, in the order of its nodes.
fn endpoint(
    cx: &mut Cx<'_>,
    value: &Value,
    graph: &Graph,
    comparable: &mut Comparison,
) -> Result<Vec<Bdd>, Error> {
    let value = match value {
        Value::Bool(truth) => ops::boolean_atom(cx, truth)?,
        other => ops::element(cx, other.clone())?,
    };
    let alternatives = match ops::live_alternatives(cx, &value, "spare code as a graph node")? {
        Some(alternatives) => alternatives,
        None => vec![(ops::key(cx, &value)?, cx.manager.constant(true))],
    };
    comparable.admit(alternatives.iter().map(|(key, _)| key))?;
    let mut out = vec![cx.manager.constant(false); graph.nodes.len()];
    for (key, when) in &alternatives {
        if let (Some(at), Some(active)) = (graph.nodes.position(key), graph.nodes.get(key)) {
            out[at] = cx.manager.and(when, active)?;
        }
    }
    Ok(out)
}

/// The most components, over all states, that one graph can have.
const COMPONENTS: usize = 4096;

/// `ConnectedComponents(graph)`: a set of nodes is a component where its
/// first node reaches every other one of it and no node outside it.
fn components(cx: &mut Cx<'_>, graph: &Graph) -> Result<Value, Error> {
    let keys: Vec<Key> = graph.nodes.keys().cloned().collect();
    let mut out = Members::default();
    for first in 0..keys.len() {
        let mut start = vec![cx.manager.constant(false); keys.len()];
        start[first] = graph
            .nodes
            .get(&keys[first])
            .cloned()
            .ok_or_else(|| Error::Bug("a graph node without its condition".to_owned()))?;
        let reached = graph.closure(cx, start, false)?;
        let mut when = reached[first].clone();
        for earlier in &reached[..first] {
            let apart = cx.manager.not(earlier)?;
            when = cx.manager.and(&when, &apart)?;
        }
        // Each later node splits the states by whether it is reached.
        let mut parts = vec![(vec![first], when)];
        for (at, there) in reached.iter().enumerate().skip(first + 1) {
            let apart = cx.manager.not(there)?;
            let mut split = Vec::with_capacity(parts.len());
            for (part, when) in parts {
                let with = cx.manager.and(&when, there)?;
                let without = cx.manager.and(&when, &apart)?;
                if !cx.manager.is_false(&with) {
                    split.push((part.iter().copied().chain([at]).collect(), with));
                }
                if !cx.manager.is_false(&without) {
                    split.push((part, without));
                }
            }
            parts = split;
            require(
                out.items.len() + parts.len() <= COMPONENTS,
                "ConnectedComponents with more than 4096 possible components",
            )?;
        }
        for (part, when) in parts {
            if cx.manager.is_false(&when) {
                continue;
            }
            let truth = cx.manager.constant(true);
            let part: Members = part
                .into_iter()
                .map(|at| (keys[at].clone(), truth.clone()))
                .collect();
            out.items.insert(ops::set_key(cx, &part)?, when);
        }
    }
    Ok(out.into())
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
