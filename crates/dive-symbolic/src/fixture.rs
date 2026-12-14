//! Reachability replay fixtures.
//!
//! A bound model exported as the body of a `dive-symbolic-replay-v1`
//! document: the initial states, constraint, checks, symmetry equations and
//! action partitions as one shared node list. The body must equal the Python
//! exporter's node for node, which checks the whole bind without running a
//! search.
//!
//! The node list has complement edges: reference 1 is TRUE, node `k` of
//! the list is reference `k + 2`, a negative reference is a complemented
//! edge, and each node is `[level, low, high]`. Nodes are numbered in the
//! order a depth-first walk finishes them, the diagrams taken in document
//! order.
//!
//! [`export`] returns the fields the bind determines, in the fixture's key
//! order, followed by `nodes`. A complete fixture puts `format`, `model`,
//! `engine` and `schedule` before them and `expected` before `nodes`, and
//! is written with [`Style::COMPACT`](crate::pyjson::Style::COMPACT).
//!
//! Ported from `scripts/symbolic/export_replay.py` (`bits_problem`,
//! `Encoder`, `encode`).

use std::collections::HashMap;

use dive_bdd::BddNode;
use num_bigint::BigUint;

use crate::bdd::{Bdd, Bit, Manager};
use crate::error::{Error, require};
use crate::model::{Cx, Parts};
use crate::ordered::OrderedMap;
use crate::partition;
use crate::pyjson::Json;
use crate::report::Row;

/// The shared node list of every diagram in a document.
struct Encoder {
    ids: HashMap<Bdd, i64>,
    nodes: Vec<[i64; 3]>,
}

impl Encoder {
    fn new(manager: &Manager) -> Self {
        Self {
            ids: HashMap::from([(manager.constant(true), 1)]),
            nodes: Vec::new(),
        }
    }

    /// The regular node of `edge` and whether the edge is complemented.
    fn regular(manager: &mut Manager, edge: &Bdd) -> Result<(Bdd, bool), Error> {
        if manager.is_complemented(edge)? {
            Ok((manager.not(edge)?, true))
        } else {
            Ok((edge.clone(), false))
        }
    }

    /// The reference of a diagram whose regular node is numbered.
    fn known(&self, manager: &mut Manager, edge: &Bdd) -> Result<i64, Error> {
        let (node, complemented) = Self::regular(manager, edge)?;
        let id = *self
            .ids
            .get(&node)
            .ok_or_else(|| Error::Bug("a fixture node was not numbered".to_owned()))?;
        Ok(if complemented { -id } else { id })
    }

    /// The reference of `root`, numbering the nodes it adds.
    fn reference(&mut self, manager: &mut Manager, root: &Bdd) -> Result<i64, Error> {
        let mut stack = vec![Self::regular(manager, root)?.0];
        while let Some(node) = stack.last().cloned() {
            if self.ids.contains_key(&node) {
                stack.pop();
                continue;
            }
            let BddNode::Inner { var, low, high } = manager.node(&node)? else {
                return Err(Error::Bug(
                    "a fixture diagram has a second terminal".to_owned(),
                ));
            };
            let mut missing = Vec::new();
            for child in [&low, &high] {
                let (child, _) = Self::regular(manager, child)?;
                if !self.ids.contains_key(&child) {
                    missing.push(child);
                }
            }
            if !missing.is_empty() {
                manager.check()?;
                stack.extend(missing);
                continue;
            }
            let level = i64::from(var.index());
            let low = self.known(manager, &low)?;
            let high = self.known(manager, &high)?;
            self.nodes.push([level, low, high]);
            let id = i64::try_from(self.nodes.len()).unwrap_or(i64::MAX) + 1;
            self.ids.insert(node, id);
            stack.pop();
        }
        self.known(manager, root)
    }
}

/// One check of the fixture: what it is called, what kind it is and where
/// it is checked, with the states that pass it.
pub struct Check {
    /// The configured property or generated obligation.
    pub name: String,
    /// The obligation's kind.
    pub kind: &'static str,
    /// Check the complete reached set instead of every layer.
    pub final_only: bool,
    /// States satisfying the obligation.
    pub holds: Bdd,
}

/// An image and the sources at which it counts as a generated occurrence.
pub struct Action {
    /// The sources to expand.
    pub guard: Bdd,
    /// The sources to count, including clipped destinations.
    pub count_guard: Bdd,
    /// The image's relational steps.
    pub partitions: Parts,
}

/// The diagrams and variable order of a replay fixture.
pub struct Problem {
    /// Current state bits in allocation order.
    pub variables: Vec<Bit>,
    /// Every initial state.
    pub initial: Bdd,
    /// States the search admits for expansion.
    pub constraint: Bdd,
    /// Initial occurrences before deduplication.
    pub initial_generated: BigUint,
    /// Actions in witness order.
    pub actions: Vec<Action>,
    /// Properties in checking order.
    pub checks: Vec<Check>,
    /// The fixed-point equations of each symmetry map, including identity.
    pub count: Vec<Vec<Bdd>>,
}

/// The permutations of `0..size` in lexicographic order:
/// `itertools.permutations(range(size))`.
fn permutations(size: usize) -> Vec<Vec<usize>> {
    let mut current: Vec<usize> = (0..size).collect();
    let mut all = vec![current.clone()];
    loop {
        let Some(pivot) = (1..current.len())
            .rev()
            .find(|&at| current[at - 1] < current[at])
            .map(|at| at - 1)
        else {
            return all;
        };
        let Some(swap) = (pivot + 1..current.len())
            .rev()
            .find(|&at| current[at] > current[pivot])
        else {
            return all;
        };
        current.swap(pivot, swap);
        current[pivot + 1..].reverse();
        all.push(current.clone());
    }
}

/// The equations each group element fixes. Under index symmetry, one
/// conjunction of bit equalities per permutation of the role indices, the
/// identity's true; under value-permutation symmetry, one equation per
/// renamed coordinate of each element, the identity's none.
fn count_equations(cx: &mut Cx<'_>) -> Result<Vec<Vec<Bdd>>, Error> {
    if !cx.model.symmetry {
        return Ok(vec![Vec::new()]);
    }
    if let Some(equations) = crate::symmetry::permuted::count_equations(cx)? {
        return Ok(equations);
    }
    let roles = cx.model.roles.clone();
    let mut equations = Vec::new();
    for perm in permutations(roles.len()) {
        let mut terms = Vec::new();
        for (t, &u) in perm.iter().enumerate() {
            if t == u {
                continue;
            }
            for (x, y) in roles[t].iter().zip(&roles[u]) {
                let left = cx.manager.current(*x)?;
                let right = cx.manager.current(*y)?;
                terms.push(cx.manager.equiv(&left, &right)?);
            }
        }
        equations.push(vec![cx.manager.conjunction(&terms)?]);
    }
    Ok(equations)
}

/// The checks of the bound model, in the fixture's order: the encoding
/// check while sources emit outside the layout, the invariants, deadlock.
fn checks(cx: &mut Cx<'_>, actions: &[(Bdd, Parts)]) -> Result<Vec<Check>, Error> {
    // The fixture has no check for a recorded partial operator.
    require(
        cx.model.no_partials(cx.manager),
        "replay fixture with a partial operator that can fail",
    )?;
    let mut checks = Vec::new();
    if !cx.manager.is_false(&cx.model.invalid_sources) {
        let emitted = cx
            .manager
            .and(&cx.model.constraint, &cx.model.invalid_sources)?;
        checks.push(Check {
            name: "assignment outside finite layout".to_owned(),
            kind: "encoding",
            final_only: false,
            holds: cx.manager.not(&emitted)?,
        });
    }
    for (name, property) in &cx.model.properties {
        checks.push(Check {
            name: name.clone(),
            kind: "invariant",
            final_only: false,
            holds: property.clone(),
        });
    }
    if cx.model.doc.check_deadlock {
        let enabled = cx.manager.any(actions.iter().map(|(guard, _)| guard))?;
        let excluded = cx.manager.not(&cx.model.constraint)?;
        checks.push(Check {
            name: "deadlock".to_owned(),
            kind: "deadlock",
            final_only: false,
            holds: cx.manager.or(&excluded, &enabled)?,
        });
    }
    Ok(checks)
}

/// A partition shared by content: its relation's reference and the levels
/// it quantifies and renames, each sorted.
type PartitionKey = (i64, Vec<u32>, Vec<(u32, u32)>);

/// The `actions` of the fixture: each action's guard, its counting guard
/// (the same diagram) and the indices of its partitions, which are added to
/// `partitions` on first sight.
fn action_rows(
    manager: &mut Manager,
    encoder: &mut Encoder,
    actions: &[Action],
    partitions: &mut OrderedMap<PartitionKey, usize>,
) -> Result<Vec<Json>, Error> {
    let mut rows = Vec::with_capacity(actions.len());
    for action in actions {
        let guard = encoder.reference(manager, &action.guard)?;
        let count_guard = encoder.reference(manager, &action.count_guard)?;
        let mut ids = Vec::with_capacity(action.partitions.len());
        for part in action.partitions.iter() {
            let relation = encoder.reference(manager, &part.relation)?;
            let mut quantify: Vec<u32> = part.quantify.iter().map(|var| var.index()).collect();
            quantify.sort_unstable();
            let mut rename: Vec<(u32, u32)> = part
                .rename
                .iter()
                .map(|(source, target)| (source.index(), target.index()))
                .collect();
            rename.sort_unstable();
            let next = partitions.len();
            ids.push(Json::from(
                *partitions.get_or_insert_with((relation, quantify, rename), || next),
            ));
        }
        rows.push(Json::object([
            ("guard", Json::from(guard)),
            ("count_guard", Json::from(count_guard)),
            ("partitions", Json::Array(ids)),
        ]));
    }
    Ok(rows)
}

/// One entry of the fixture's `partitions`.
fn partition_row((relation, quantify, rename): &PartitionKey) -> Json {
    let level = |level: u32| Json::from(u64::from(level));
    Json::object([
        ("relation", Json::from(*relation)),
        (
            "quantify",
            Json::Array(quantify.iter().map(|&at| level(at)).collect()),
        ),
        (
            "rename",
            Json::Array(
                rename
                    .iter()
                    .map(|&(source, target)| Json::Array(vec![level(source), level(target)]))
                    .collect(),
            ),
        ),
    ])
}

/// The body of the replay fixture of the bound model: `levels`,
/// `variables`, `initial`, `constraint`, `initial_generated`, `actions`,
/// `checks`, `count`, `partitions` and `nodes`.
///
/// # Errors
///
/// A stop, or a refusal if the model's count equations cannot be exported.
pub fn export(cx: &mut Cx<'_>) -> Result<Json, Error> {
    let actions = partition::actions(cx)?;
    let checks = checks(cx, &actions)?;
    let count = count_equations(cx)?;
    let problem = Problem {
        variables: cx.model.variables().collect(),
        initial: cx.model.initial.clone(),
        constraint: cx.model.constraint.clone(),
        initial_generated: cx.model.initial_generated.clone(),
        actions: actions
            .into_iter()
            .map(|(guard, partitions)| Action {
                count_guard: guard.clone(),
                guard,
                partitions,
            })
            .collect(),
        checks,
        count,
    };
    encode(cx.manager, &problem)
}

/// Encodes the bound replay diagrams into one shared node list.
///
/// # Errors
/// A stop or a diagram or variable outside the manager.
pub fn encode(manager: &mut Manager, problem: &Problem) -> Result<Json, Error> {
    let mut encoder = Encoder::new(manager);
    let variables = problem
        .variables
        .iter()
        .map(|bit| {
            let name = manager
                .name(bit.current())
                .ok_or_else(|| Error::Bug("unknown replay fixture variable".to_owned()))?;
            Ok(Json::object([
                ("name", Json::from(name)),
                ("current", Json::from(u64::from(bit.current().index()))),
                ("next", Json::from(u64::from(bit.next().index()))),
            ]))
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let initial = encoder.reference(manager, &problem.initial)?;
    let constraint = encoder.reference(manager, &problem.constraint)?;
    let mut partitions: OrderedMap<PartitionKey, usize> = OrderedMap::new();
    let action_rows = action_rows(manager, &mut encoder, &problem.actions, &mut partitions)?;
    let mut check_rows = Vec::with_capacity(problem.checks.len());
    for check in &problem.checks {
        let holds = encoder.reference(manager, &check.holds)?;
        check_rows.push(Json::object([
            ("name", Json::from(check.name.as_str())),
            ("kind", Json::from(check.kind)),
            (
                "when",
                Json::from(if check.final_only { "final" } else { "layer" }),
            ),
            ("holds", Json::from(holds)),
        ]));
    }
    let mut permutations = Vec::with_capacity(problem.count.len());
    for equations in &problem.count {
        let mut refs = Vec::with_capacity(equations.len());
        for equation in equations {
            refs.push(Json::from(encoder.reference(manager, equation)?));
        }
        permutations.push(Json::Array(refs));
    }
    let partition_rows: Vec<Json> = partitions.keys().map(partition_row).collect();
    let nodes: Vec<Json> = encoder
        .nodes
        .iter()
        .map(|node| Json::Array(node.iter().map(|&value| Json::from(value)).collect()))
        .collect();
    Ok(Json::object([
        ("levels", Json::from(variables.len() * 2)),
        ("variables", Json::Array(variables)),
        ("initial", Json::from(initial)),
        ("constraint", Json::from(constraint)),
        (
            "initial_generated",
            Json::from(problem.initial_generated.to_string()),
        ),
        ("actions", Json::Array(action_rows)),
        ("checks", Json::Array(check_rows)),
        (
            "count",
            Json::object([("permutations", Json::Array(permutations))]),
        ),
        ("partitions", Json::Array(partition_rows)),
        ("nodes", Json::Array(nodes)),
    ]))
}

/// Adds the replay format, model identity, measurements and schedule to a
/// bound fixture body. The replay runner records the expected result.
///
/// # Errors
/// A body that is not an object.
pub fn capture(body: Json, model: Json, engine: Json, retain_layers: bool) -> Result<Json, Error> {
    let Json::Object(body) = body else {
        return Err(Error::Bug(
            "a replay fixture body is not an object".to_owned(),
        ));
    };
    let fields = [
        ("format".to_owned(), Json::from("dive-symbolic-replay-v1")),
        ("model".to_owned(), model),
        ("engine".to_owned(), engine),
        (
            "schedule".to_owned(),
            Json::object([
                ("layers", Json::from("breadth-first")),
                ("source", Json::from("reached-if-fewer-nodes-else-frontier")),
                ("image", Json::from("guard-then-partitions-in-order")),
                ("union", Json::from("actions-in-order")),
                ("retain_layers", Json::from(retain_layers)),
            ]),
        ),
    ];
    Ok(Json::object(fields.into_iter().chain(body)))
}

/// Records the independent native engine check and ignores search metrics
/// that the replay schedule does not reproduce.
///
/// # Errors
/// A missing result field.
pub fn reference(row: &Row) -> Result<Json, Error> {
    let field = |name: &str| {
        row.get(name)
            .ok_or_else(|| Error::Bug(format!("replay reference row lacks {name}")))
    };
    let depth = field("depth")?.clone();
    if field("verdict")?.as_str() == Some("success") {
        let count = |name| match field(name)? {
            Json::Int(value) => Ok(Json::from(value.to_string())),
            Json::Str(value) => Ok(Json::from(value.as_str())),
            _ => Err(Error::Bug(format!(
                "replay reference {name} is not a count"
            ))),
        };
        Ok(Json::object([
            ("verdict", Json::from("success")),
            ("distinct", count("distinct")?),
            ("generated", count("generated")?),
            ("depth", depth),
            ("reachable_bdd_nodes", field("reachable_bdd_nodes")?.clone()),
        ]))
    } else {
        let ending = field("ending")?;
        let name = ending
            .get("name")
            .or_else(|| ending.get("kind"))
            .ok_or_else(|| Error::Bug("replay reference violation lacks a name".to_owned()))?;
        Ok(Json::object([
            ("verdict", Json::from("violation")),
            ("check", name.clone()),
            ("depth", depth),
        ]))
    }
}

/// Writes the identity of the exporting engine and the caller's measurements.
/// The optional check gives the elapsed seconds, reference result and peak RSS
/// in KiB when the caller can measure it.
#[must_use]
pub fn engine_metadata(
    memory: usize,
    bind_seconds: f64,
    check: Option<(f64, Json, Option<u64>)>,
) -> Json {
    let mut engine = Row::new();
    engine
        .insert("package", "dive-bdd")
        .insert("memory_estimate", memory)
        .insert("reordering", false)
        .insert("bind_seconds", Json::Float(bind_seconds));
    if let Some((duration, reference, peak_rss_kib)) = check {
        engine
            .insert("check_seconds", Json::Float(duration))
            .insert("reference", reference);
        if let Some(rss) = peak_rss_kib {
            engine.insert("peak_rss_kib", rss);
        }
    }
    engine.to_json()
}

#[cfg(test)]
mod tests {
    use super::permutations;

    #[test]
    fn permutations_come_in_itertools_order() {
        assert_eq!(permutations(0), vec![Vec::<usize>::new()]);
        assert_eq!(permutations(1), vec![vec![0]]);
        assert_eq!(
            permutations(3),
            vec![
                vec![0, 1, 2],
                vec![0, 2, 1],
                vec![1, 0, 2],
                vec![1, 2, 0],
                vec![2, 0, 1],
                vec![2, 1, 0]
            ]
        );
    }
}
