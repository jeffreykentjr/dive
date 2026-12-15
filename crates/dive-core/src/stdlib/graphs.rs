//! Graph overrides from CommunityModules `78b98ae`. Argument validation and
//! demand follow `dive-eval::community`; checked membership precedes indexing.

use dive_ir::StdOp;

use super::{arg, arg_error, enumerable, refuse};
use crate::eval::Machine;
use crate::node::Kind;
use crate::{Error, Handle};

pub(super) fn implements(op: StdOp) -> bool {
    matches!(
        op,
        StdOp::GraphsAreConnectedIn
            | StdOp::GraphsSimplePath
            | StdOp::GraphsIsStronglyConnected
            | StdOp::UndirectedGraphsAreConnectedIn
            | StdOp::UndirectedGraphsSimplePath
            | StdOp::UndirectedGraphsConnectedComponents
    )
}

struct Graph {
    set: Handle,
    nodes: Vec<Handle>,
    edges: Handle,
}

/// `toSetEnum` leaves explicit collections raw. Empty products convert without
/// enumerating their axes; other non-explicit conversions keep their guards.
fn set_conversion(m: &mut Machine, op: StdOp, value: Handle) -> Result<Option<Handle>, Error> {
    if value.is_compound() && matches!(m.heap.view(value).kind, Kind::Set | Kind::SetEnum) {
        return Ok(Some(value));
    }
    if value.is_compound() && m.heap.view(value).kind == Kind::Product {
        let (empty, work) = m.heap.product_empty(value)?;
        m.charge(work)?;
        if empty == Some(true) {
            return Ok(Some(m.heap.empty_set()));
        }
        // A product of explicit axes over an unbuilt literal (ADR 0172
        // rule 1) stays as written: its edges are enumerated only when an
        // answer needs them.
        let axes = &m.heap.view(value).data;
        let kind = |axis: &Handle| axis.is_compound().then(|| m.heap.view(*axis).kind);
        if !m.heap.store().semantics().tlc_comparisons
            && axes
                .iter()
                .all(|a| matches!(kind(a), Some(Kind::Set | Kind::SetEnum)))
            && axes.iter().any(|a| kind(a) == Some(Kind::SetEnum))
        {
            return Ok(Some(value));
        }
    }
    Ok(enumerable(m, op, value)?.map(|_| value))
}

pub(super) fn call(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    match op {
        StdOp::GraphsAreConnectedIn | StdOp::UndirectedGraphsAreConnectedIn => {
            connected(m, op, arg(args, 0)?, arg(args, 1)?, arg(args, 2)?)
        }
        StdOp::GraphsSimplePath | StdOp::UndirectedGraphsSimplePath => {
            simple_paths(m, op, arg(args, 0)?)
        }
        StdOp::GraphsIsStronglyConnected => strongly_connected(m, op, arg(args, 0)?),
        StdOp::UndirectedGraphsConnectedComponents => components(m, op, arg(args, 0)?),
        _ => Err(Error::internal("not a graph operator")),
    }
}

fn graph(m: &mut Machine, op: StdOp, position: &str, value: Handle) -> Result<Graph, Error> {
    let kind = if op.module() == "Graphs" {
        "graph"
    } else {
        "undirected graph"
    };
    let bad = |detail: &str| arg_error(position, op.name(), &format!("{kind} {detail}"));
    if !value.is_compound() {
        return Err(bad("record with a node and an edge field"));
    }
    let record = m.heap.view(value);
    if record.kind == Kind::Lambda {
        return Err(refuse(
            op,
            "a lazy graph record whose conversion is not proved",
        ));
    }
    if (record.kind != Kind::Fcn || record.keys().iter().any(|key| key.as_str_id().is_none()))
        && (!record.kind.is_fcn() || !record.data.is_empty())
    {
        return Err(bad("record with a node and an edge field"));
    }
    let field = |name: &str| {
        record
            .keys()
            .iter()
            .zip(record.values())
            .find_map(|(&key, &v)| {
                key.as_str_id()
                    .and_then(|id| m.heap.store().strings().text(id))
                    .filter(|text| text.as_ref() == name)
                    .map(|_| v)
            })
    };
    let (nodes, edges) = (field("node"), field("edge"));
    let Some(nodes) = nodes else {
        return Err(bad("record whose node field is a set"));
    };
    let Some(nodes) = set_conversion(m, op, nodes)? else {
        return Err(bad("record whose node field is a set"));
    };
    let Some(edges) = edges else {
        // The argument diagnostic prints the graph. Preserve the existing
        // checked node normalization/refusal on that actual error path.
        enumerable(m, op, nodes)?;
        return Err(bad("record whose edge field is a set"));
    };
    let Some(edges) = set_conversion(m, op, edges)? else {
        enumerable(m, op, nodes)?;
        return Err(bad("record whose edge field is a set"));
    };
    let mut nodes = enumerable(m, op, nodes)?
        .ok_or_else(|| Error::internal("a validated graph node set changed kind"))?;
    let set = m.heap.set_from(&mut nodes);
    Ok(Graph { set, nodes, edges })
}

/// What an edge is to a graph operator: a pair of endpoints, a value that
/// is no pair whatever TLA+ leaves open, or (TLA+ comparisons only) a value
/// whose pairhood depends on an equality TLA+ leaves open, with the error
/// that stands if the answer depends on it.
enum Edge {
    Pair(Handle, Handle),
    NotPair,
    Uncertain(Error),
}

fn endpoints(m: &mut Machine, op: StdOp, edge: Handle) -> Result<Edge, Error> {
    let tla = !m.heap.store().semantics().tlc_comparisons;
    if op.module() != "Graphs" {
        if tla && !(edge.is_compound() && m.heap.view(edge).kind == Kind::Set) {
            // A set edge `{a, b}`: only an untyped model value is certainly
            // no such set (ADR 0172); a function, scalar or unbuilt literal
            // may be one.
            return Ok(if certainly_unequal_to_any(m, edge) {
                Edge::NotPair
            } else {
                Edge::Uncertain(uncertain_edge(m, edge))
            });
        }
        return Ok(match enumerable(m, op, edge)? {
            Some(nodes) if nodes.len() == 1 => Edge::Pair(nodes[0], nodes[0]),
            Some(nodes) if nodes.len() == 2 => Edge::Pair(nodes[0], nodes[1]),
            _ => Edge::NotPair,
        });
    }
    if edge.is_compound() {
        let view = m.heap.view(edge);
        if view.kind == Kind::IntFcn && view.lo == 1 && view.data.len() == 2 {
            return Ok(Edge::Pair(view.data[0], view.data[1]));
        }
    }
    if !tla || not_a_pair(m, edge) {
        return Ok(Edge::NotPair);
    }
    Ok(Edge::Uncertain(uncertain_edge(m, edge)))
}

/// Whether `edge` differs from every tuple `<<a, b>>` whatever TLA+ leaves
/// open: a function whose domain is not `{1, 2}` by size or by integer keys,
/// a string of another length, or an untyped model value.
fn not_a_pair(m: &Machine, edge: Handle) -> bool {
    if certainly_unequal_to_any(m, edge) {
        return true;
    }
    if let Some(id) = edge.as_str_id() {
        return m
            .heap
            .store()
            .strings()
            .text(id)
            .is_some_and(|text| text.chars().count() != 2);
    }
    if !edge.is_compound() {
        return false;
    }
    let view = m.heap.view(edge);
    match view.kind {
        Kind::IntFcn => true,
        Kind::Fcn => {
            let keys = view.keys();
            keys.len() != 2 || keys.iter().all(|k| k.as_int().is_some())
        }
        _ => false,
    }
}

/// An untyped model value, which equals no other value.
fn certainly_unequal_to_any(m: &Machine, edge: Handle) -> bool {
    edge.as_model_id().is_some() && crate::compare::mv_type(&m.heap, edge).is_none()
}

fn uncertain_edge(m: &Machine, edge: Handle) -> Error {
    crate::eq3::undecided(&format!(
        "whether the edge {} joins two nodes",
        crate::eq3::show(&m.heap, edge)
    ))
}

/// Membership establishes the comparison contract before extensional lookup.
fn node_index(m: &mut Machine, graph: &Graph, node: Handle) -> Result<Option<usize>, Error> {
    m.charge(1)?;
    if !m.member(node, graph.set)? {
        return Ok(None);
    }
    graph
        .nodes
        .binary_search_by(|&value| m.heap.cmp(value, node))
        .map(Some)
        .map_err(|_| Error::internal("graph member has no extensional node index"))
}

/// The arcs between nodes, in edge order. Under TLA+ comparisons an edge
/// that may or may not join two nodes (its shape or an endpoint's
/// membership depends on an equality TLA+ leaves open) is left out and its
/// error returned: the operators are monotone in their edges, so an answer
/// the remaining arcs give TRUE stands, and any other needs the error.
fn adjacency(
    m: &mut Machine,
    op: StdOp,
    graph: &Graph,
    transpose: bool,
) -> Result<(Vec<Vec<usize>>, Option<Error>), Error> {
    m.charge(graph.nodes.len())?;
    let mut arcs = vec![Vec::new(); graph.nodes.len()];
    let mut uncertain = None;
    let tla = !m.heap.store().semantics().tlc_comparisons;
    let edges =
        if tla && graph.edges.is_compound() && m.heap.view(graph.edges).kind == Kind::SetEnum {
            // An unbuilt edge set (ADR 0172 rule 1), read as written: a
            // duplicate under some identification adds no arc.
            m.heap.view(graph.edges).data.to_vec()
        } else {
            enumerable(m, op, graph.edges)?
                .ok_or_else(|| Error::internal("a validated graph edge set changed kind"))?
        };
    for edge in edges {
        m.charge(1)?;
        let (from, to) = match endpoints(m, op, edge)? {
            Edge::Pair(from, to) => (from, to),
            Edge::NotPair => continue,
            Edge::Uncertain(e) => {
                uncertain.get_or_insert(e);
                continue;
            }
        };
        let mut open = None;
        let mut index = |m: &mut Machine, node| match node_index(m, graph, node) {
            Ok(i) => Ok(i.map(Some)),
            Err(e) if tla && crate::eq3::is_open(&e) => {
                open.get_or_insert(e);
                Ok(Some(None))
            }
            Err(e) => Err(e),
        };
        let Some(from) = index(m, from)? else {
            continue;
        };
        let Some(to) = index(m, to)? else {
            continue;
        };
        let (Some(from), Some(to)) = (from, to) else {
            if let Some(e) = open {
                uncertain.get_or_insert(e);
            }
            continue;
        };
        let (from, to) = if transpose { (to, from) } else { (from, to) };
        arcs[from].push(to);
        if op.module() != "Graphs" && from != to {
            arcs[to].push(from);
        }
    }
    Ok((arcs, uncertain))
}

/// The arcs of a graph whose every edge is certain: the result of an
/// operator that is not monotone in its edges needs them all.
fn certain_adjacency(m: &mut Machine, op: StdOp, graph: &Graph) -> Result<Vec<Vec<usize>>, Error> {
    match adjacency(m, op, graph, false)? {
        (_, Some(e)) => Err(e),
        (arcs, None) => Ok(arcs),
    }
}

fn reachable(m: &mut Machine, arcs: &[Vec<usize>], source: usize) -> Result<Vec<bool>, Error> {
    m.charge(arcs.len())?;
    let mut seen = vec![false; arcs.len()];
    let mut pending = vec![source];
    seen[source] = true;
    while let Some(node) = pending.pop() {
        for &next in &arcs[node] {
            m.charge(1)?;
            if !seen[next] {
                seen[next] = true;
                pending.push(next);
            }
        }
    }
    Ok(seen)
}

fn connected(
    m: &mut Machine,
    op: StdOp,
    from: Handle,
    to: Handle,
    value: Handle,
) -> Result<Handle, Error> {
    let graph = graph(m, op, "third", value)?;
    let Some(from_index) = node_index(m, &graph, from)? else {
        return Ok(Handle::FALSE);
    };
    let Some(to_index) = node_index(m, &graph, to)? else {
        return Ok(Handle::FALSE);
    };
    if crate::compare::equals(&m.heap, from, to)? {
        return Ok(Handle::TRUE);
    }
    let (arcs, uncertain) = adjacency(m, op, &graph, false)?;
    if reachable(m, &arcs, from_index)?[to_index] {
        return Ok(Handle::TRUE);
    }
    uncertain.map_or(Ok(Handle::FALSE), Err)
}

fn strongly_connected(m: &mut Machine, op: StdOp, value: Handle) -> Result<Handle, Error> {
    let graph = graph(m, op, "first", value)?;
    if graph.nodes.is_empty() {
        return Ok(Handle::TRUE);
    }
    let (arcs, uncertain) = adjacency(m, op, &graph, false)?;
    if reachable(m, &arcs, 0)?.contains(&false) {
        return uncertain.map_or(Ok(Handle::FALSE), Err);
    }
    let (arcs, _) = adjacency(m, op, &graph, true)?;
    if reachable(m, &arcs, 0)?.contains(&false) {
        return uncertain.map_or(Ok(Handle::FALSE), Err);
    }
    Ok(Handle::TRUE)
}

fn components(m: &mut Machine, op: StdOp, value: Handle) -> Result<Handle, Error> {
    let graph = graph(m, op, "first", value)?;
    let arcs = certain_adjacency(m, op, &graph)?;
    let mut seen = vec![false; graph.nodes.len()];
    let mut result = Vec::new();
    for root in 0..graph.nodes.len() {
        m.charge(1)?;
        if seen[root] {
            continue;
        }
        let mut pending = vec![root];
        let mut component = Vec::new();
        seen[root] = true;
        while let Some(node) = pending.pop() {
            component.push(graph.nodes[node]);
            for &next in &arcs[node] {
                m.charge(1)?;
                if !seen[next] {
                    seen[next] = true;
                    pending.push(next);
                }
            }
        }
        result.push(m.heap.set_from(&mut component));
    }
    Ok(m.heap.set_from(&mut result))
}

fn simple_paths(m: &mut Machine, op: StdOp, value: Handle) -> Result<Handle, Error> {
    let graph = graph(m, op, "first", value)?;
    let arcs = certain_adjacency(m, op, &graph)?;
    let mut seen = vec![false; graph.nodes.len()];
    let mut path = Vec::new();
    let mut stack = Vec::new();
    let mut result = Vec::new();
    for root in 0..graph.nodes.len() {
        seen[root] = true;
        path.push(graph.nodes[root]);
        stack.push((root, 0));
        m.charge(1)?;
        result.push(m.heap.tuple(&path));
        while let Some((node, offset)) = stack.last_mut() {
            m.charge(1)?;
            if let Some(&next) = arcs[*node].get(*offset) {
                *offset += 1;
                if !seen[next] {
                    seen[next] = true;
                    path.push(graph.nodes[next]);
                    result.push(m.heap.tuple(&path));
                    stack.push((next, 0));
                }
            } else {
                seen[*node] = false;
                stack.pop();
                path.pop();
            }
        }
    }
    // Keep TLC's unnormalized DFS-prefix order until a caller demands it.
    Ok(m.heap.set_enum(&result))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memo::Memo;
    use crate::{Opts, Store};
    use std::sync::Arc;

    fn machine() -> Machine {
        Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            Memo::new(&[]),
        )
    }

    fn record(m: &mut Machine, nodes: Handle, edges: Handle) -> Result<Handle, Error> {
        let node_key = m.heap.string("node")?;
        let edge_key = m.heap.string("edge")?;
        Ok(m.heap
            .fcn_from_pairs(&mut [(node_key, nodes), (edge_key, edges)]))
    }

    #[test]
    fn distinct_compound_handles_are_extensional_nodes() -> Result<(), Error> {
        let mut m = machine();
        let one = m.heap.int_from_i64(1);
        let two = m.heap.int_from_i64(2);
        let first = m.heap.tuple(&[one]);
        let second = m.heap.tuple(&[two]);
        let nodes = m.heap.set_from(&mut vec![first, second]);
        let same_first = m.heap.tuple(&[one]);
        let same_second = m.heap.tuple(&[two]);
        assert_ne!(first, same_first);
        let edge = m.heap.tuple(&[same_first, same_second]);
        let back = m.heap.tuple(&[same_second, same_first]);
        let edges = m.heap.set_from(&mut vec![edge, back]);
        let graph = record(&mut m, nodes, edges)?;
        assert_eq!(
            strongly_connected(&mut m, StdOp::GraphsIsStronglyConnected, graph)?,
            Handle::TRUE
        );
        assert_eq!(
            connected(
                &mut m,
                StdOp::GraphsAreConnectedIn,
                same_first,
                same_second,
                graph
            )?,
            Handle::TRUE
        );
        let paths = simple_paths(&mut m, StdOp::GraphsSimplePath, graph)?;
        assert_eq!(m.heap.cardinality(paths)?, 4);
        Ok(())
    }

    #[test]
    fn graph_validation_and_work_limits_never_certify_a_result() -> Result<(), Error> {
        let mut m = machine();
        let one = m.heap.int_from_i64(1);
        let op = StdOp::UndirectedGraphsConnectedComponents;
        let error = components(&mut m, op, one);
        assert!(
            matches!(error, Err(ref e) if e.tlc() == Some(crate::TlcClass::eval_exception(2169)))
        );
        let empty = m.heap.empty_set();
        let malformed = record(&mut m, one, empty)?;
        let error = components(&mut m, op, malformed);
        assert!(
            matches!(error, Err(ref e) if e.tlc() == Some(crate::TlcClass::eval_exception(2169)))
        );
        let nodes = m.heap.set_from(&mut vec![one]);
        let graph = record(&mut m, nodes, empty)?;
        m.set_fuel(0);
        assert!(components(&mut m, op, graph).is_err());
        Ok(())
    }
}
