//! The `dive-symbolic-replay-v1` schedule over any [`BddManager`].
//!
//! The format and the schedule are documented in
//! `docs/developer/symbolic-preview.md`; `scripts/perf/scale/replay_reference.py`
//! is the same loop on CUDD. This file is shared by the `replay` example and
//! the `replay` integration test.

use std::fmt;
use std::time::Instant;

use dive_bdd::{
    BddError, BddManager, Config, ImageAction, ImagePart, PredicateNode, PredicateNodes, Var,
};
use num_bigint::BigUint;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

pub const FORMAT: &str = "dive-symbolic-replay-v1";

#[derive(Deserialize)]
pub struct Fixture {
    format: String,
    levels: u32,
    variables: Vec<VariableDoc>,
    nodes: Vec<(u32, i64, i64)>,
    initial: i64,
    constraint: i64,
    initial_generated: String,
    actions: Vec<ActionDoc>,
    checks: Vec<CheckDoc>,
    count: CountDoc,
    partitions: Vec<PartitionDoc>,
    schedule: ScheduleDoc,
    engine: EngineDoc,
    #[serde(default, deserialize_with = "supplied_expected")]
    expected: Option<Expected>,
    model: Option<serde_json::Value>,
}

#[derive(Deserialize, Serialize)]
struct EngineDoc {
    memory_estimate: usize,
    #[serde(flatten)]
    metadata: serde_json::Map<String, serde_json::Value>,
}

#[derive(Deserialize)]
struct VariableDoc {
    name: String,
    current: u32,
    next: u32,
}

#[derive(Deserialize)]
struct ActionDoc {
    guard: i64,
    count_guard: i64,
    partitions: Vec<usize>,
}

#[derive(Deserialize)]
struct CheckDoc {
    name: String,
    when: String,
    holds: i64,
}

#[derive(Deserialize)]
struct CountDoc {
    permutations: Vec<Vec<i64>>,
}

#[derive(Deserialize)]
struct PartitionDoc {
    relation: i64,
    quantify: Vec<u32>,
    rename: Vec<(u32, u32)>,
}

#[derive(Deserialize)]
struct ScheduleDoc {
    retain_layers: bool,
}

/// The exporting engine's results.
#[derive(Deserialize)]
pub struct Expected {
    verdict: String,
    check: Option<String>,
    depth: usize,
    distinct: Option<String>,
    generated: Option<String>,
    reachable_bdd_nodes: Option<usize>,
    iterations: Vec<Iteration>,
}

fn supplied_expected<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<Expected>, D::Error> {
    Expected::deserialize(deserializer).map(Some)
}

/// Node counts of one layer before its images, counted as `Cudd_DagSize`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct Iteration {
    pub frontier_nodes: usize,
    reached_nodes: usize,
    source: String,
    source_nodes: usize,
}

#[derive(Debug)]
pub enum ReplayError {
    Bdd(BddError),
    Fixture(String),
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bdd(error) => write!(f, "{error}"),
            Self::Fixture(reason) => write!(f, "invalid fixture: {reason}"),
        }
    }
}

impl From<BddError> for ReplayError {
    fn from(error: BddError) -> Self {
        Self::Bdd(error)
    }
}

fn invalid(reason: &str) -> ReplayError {
    ReplayError::Fixture(reason.to_owned())
}

/// What happens to a frontier once its layer has been expanded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layers {
    /// As the fixture's `schedule.retain_layers` says.
    Faithful,
    /// Keep every frontier as a handle, inside the manager.
    Retain,
    /// Keep every frontier as an exported node list, outside the manager.
    Export,
    /// Keep nothing; a violation is reconstructed by a second search.
    Drop,
}

#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// Take each layer's source from the fixture instead of comparing sizes.
    pub follow: bool,
    pub layers: Layers,
    /// Threads offered to [`BddManager::image`].
    pub threads: usize,
    /// Cluster each action's parts and guard at load, forming no relation
    /// of more than this many nodes; 0 keeps the fixture's partitions.
    pub cluster: usize,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            follow: false,
            layers: Layers::Faithful,
            threads: 1,
            cluster: 0,
        }
    }
}

/// A fixture's diagrams in one manager.
pub struct Problem<B> {
    current: Vec<Var>,
    pub all: Vec<Var>,
    initial: B,
    constraint: B,
    initial_generated: BigUint,
    actions: Vec<ImageAction<B>>,
    count_guards: Vec<B>,
    layer_checks: Vec<(String, B)>,
    final_checks: Vec<(String, B)>,
    permutations: Vec<Vec<B>>,
    retain_layers: bool,
    pub fixture_nodes: usize,
}

/// What a replay computed.
#[derive(Debug, Default)]
pub struct Outcome {
    pub verdict: &'static str,
    pub check: Option<String>,
    pub depth: usize,
    pub distinct: Option<BigUint>,
    pub generated: Option<BigUint>,
    pub reachable_bdd_nodes: Option<usize>,
    pub iterations: Vec<Iteration>,
    pub count_seconds: f64,
    /// Time inside `BddManager::image`.
    pub image_seconds: f64,
    /// Time in the layer checks.
    pub check_seconds: f64,
    /// Time counting the nodes of each layer's sets.
    pub size_seconds: f64,
    /// The frontiers kept outside the manager, first layer first.
    pub exported: Vec<ExportedLayer>,
}

/// A frontier kept outside the manager: 12 bytes a node.
#[derive(Debug)]
pub struct ExportedLayer {
    nodes: Vec<(u32, i32, i32)>,
    root: i32,
}

impl ExportedLayer {
    fn new(nodes: &PredicateNodes) -> Result<Self, ReplayError> {
        let narrow = |reference: i64| {
            i32::try_from(reference).map_err(|_| invalid("layer too large to keep exported"))
        };
        Ok(Self {
            nodes: nodes
                .nodes
                .iter()
                .map(|node| Ok((node.bit, narrow(node.low)?, narrow(node.high)?)))
                .collect::<Result<_, ReplayError>>()?,
            root: narrow(nodes.roots.first().copied().unwrap_or(-1))?,
        })
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// The node list `BddManager::import_nodes` reads, for reconstruction.
    #[allow(dead_code, reason = "only the round-trip test rebuilds a layer")]
    pub fn predicate(&self) -> PredicateNodes {
        PredicateNodes {
            nodes: self
                .nodes
                .iter()
                .map(|&(bit, low, high)| PredicateNode {
                    bit,
                    low: low.into(),
                    high: high.into(),
                })
                .collect(),
            roots: vec![self.root.into()],
        }
    }
}

impl Fixture {
    /// Parse a fixture document.
    pub fn parse(text: &str) -> Result<Self, ReplayError> {
        let fixture = Self::read(text)?;
        fixture.expected()?;
        Ok(fixture)
    }

    /// Parse a bound problem whose expected result is still to be recorded.
    pub fn parse_capture(text: &str) -> Result<Self, ReplayError> {
        let fixture = Self::read(text)?;
        if fixture.expected.is_some() {
            return Err(invalid("cannot record over existing expectations"));
        }
        Ok(fixture)
    }

    fn read(text: &str) -> Result<Self, ReplayError> {
        let fixture: Self =
            serde_json::from_str(text).map_err(|error| ReplayError::Fixture(error.to_string()))?;
        if fixture.format != FORMAT {
            return Err(invalid("expected a dive-symbolic-replay-v1 fixture"));
        }
        Ok(fixture)
    }

    pub fn expected(&self) -> Result<&Expected, ReplayError> {
        self.expected
            .as_ref()
            .ok_or_else(|| invalid("replay fixture has no expected result"))
    }

    /// The result metadata used by the performance driver.
    pub fn recording_summary(
        &self,
        expected: &serde_json::Value,
        recorded: &std::path::Path,
        size: usize,
        duration: f64,
    ) -> Result<serde_json::Value, ReplayError> {
        let metadata = &self.engine.metadata;
        if let Some(reference) = metadata.get("reference").filter(|value| !value.is_null()) {
            let matched = expected.as_object().is_some_and(|fields| {
                fields
                    .iter()
                    .filter(|(key, _)| key.as_str() != "iterations")
                    .all(|(key, value)| reference.get(key) == Some(value))
            });
            if !matched {
                return Err(invalid(
                    "fixture result disagrees with the exporting engine",
                ));
            }
        }
        Ok(serde_json::json!({
            "fixture": recorded,
            "bytes": size,
            "encoding": self.model.as_ref().and_then(|model| model.get("encoding")),
            "variables": self.variables.len(),
            "actions": self.actions.len(),
            "partitions": self.partitions.len(),
            "nodes": self.nodes.len(),
            "engine": self.engine,
            "export_seconds": duration,
            "verdict": expected.get("verdict"),
            "check": expected.get("check"),
            "distinct": expected.get("distinct"),
            "generated": expected.get("generated"),
            "depth": expected.get("depth"),
            "reachable_bdd_nodes": expected.get("reachable_bdd_nodes"),
            "layers": expected["iterations"].as_array().map(Vec::len),
        }))
    }

    /// The memory estimate the exporting engine gave CUDD, in bytes.
    pub fn memory_estimate(&self) -> usize {
        self.engine.memory_estimate
    }

    /// Each layer's recorded source: `true` for the reached set.
    pub fn recorded_sources(&self) -> Vec<bool> {
        self.expected
            .iter()
            .flat_map(|expected| &expected.iterations)
            .map(|layer| layer.source == "reached")
            .collect()
    }

    /// Rebuild every root in a fresh manager whose levels are the fixture's.
    pub fn load<M: BddManager>(
        &self,
        config: Config,
        options: &Options,
    ) -> Result<(M, Problem<M::Bdd>), ReplayError> {
        let mut names = vec![String::new(); self.levels as usize];
        for variable in &self.variables {
            for (level, name) in [
                (variable.current, variable.name.clone()),
                (variable.next, format!("{}_next", variable.name)),
            ] {
                *names
                    .get_mut(level as usize)
                    .ok_or_else(|| invalid("variable level out of range"))? = name;
            }
        }
        let mut manager = M::from_order(names, config)?;
        let all: Vec<Var> = (0..self.levels).map(Var::new).collect();

        // One import for every root, so shared nodes are built once.
        let mut roots = Vec::new();
        let mut root = |reference: i64| {
            roots.push(reference);
            roots.len() - 1
        };
        let initial = root(self.initial);
        let constraint = root(self.constraint);
        let relations: Vec<usize> = self.partitions.iter().map(|p| root(p.relation)).collect();
        let guards: Vec<(usize, usize)> = self
            .actions
            .iter()
            .map(|a| (root(a.guard), root(a.count_guard)))
            .collect();
        let checks: Vec<usize> = self.checks.iter().map(|c| root(c.holds)).collect();
        let equations: Vec<Vec<usize>> = self
            .count
            .permutations
            .iter()
            .map(|p| p.iter().map(|&e| root(e)).collect())
            .collect();
        let predicate = PredicateNodes {
            nodes: self
                .nodes
                .iter()
                .map(|&(bit, low, high)| PredicateNode { bit, low, high })
                .collect(),
            roots,
        };
        let built = manager.import_nodes(&all, &predicate)?;
        let get = |index: usize| built[index].clone();

        let vars = |levels: &[u32]| levels.iter().map(|&level| Var::new(level)).collect();
        let mut actions = Vec::with_capacity(self.actions.len());
        for (action, &(guard, _)) in self.actions.iter().zip(&guards) {
            let mut parts = Vec::with_capacity(action.partitions.len());
            for &index in &action.partitions {
                let part = self
                    .partitions
                    .get(index)
                    .ok_or_else(|| invalid("partition index out of range"))?;
                parts.push(ImagePart {
                    relation: get(relations[index]),
                    quantify: vars(&part.quantify),
                    rename: part
                        .rename
                        .iter()
                        .map(|&(next, current)| (Var::new(next), Var::new(current)))
                        .collect(),
                });
            }
            actions.push(ImageAction {
                guard: get(guard),
                parts,
            });
        }
        if options.cluster > 0 {
            actions = manager.cluster(&actions, options.cluster)?;
        }
        let checks_when = |when: &str| {
            self.checks
                .iter()
                .zip(&checks)
                .filter(|(check, _)| check.when == when)
                .map(|(check, &holds)| (check.name.clone(), get(holds)))
                .collect()
        };
        let problem = Problem {
            current: self.variables.iter().map(|v| Var::new(v.current)).collect(),
            all,
            initial: get(initial),
            constraint: get(constraint),
            initial_generated: self
                .initial_generated
                .parse()
                .map_err(|_| invalid("initial_generated is not a number"))?,
            actions,
            count_guards: guards.iter().map(|&(_, count)| get(count)).collect(),
            layer_checks: checks_when("layer"),
            final_checks: checks_when("final"),
            permutations: equations
                .iter()
                .map(|p| p.iter().map(|&e| get(e)).collect())
                .collect(),
            retain_layers: self.schedule.retain_layers,
            fixture_nodes: self.nodes.len(),
        };
        Ok((manager, problem))
    }
}

/// `states` minus the states where `holds`, compared with false.
fn violates<M: BddManager>(m: &mut M, states: &M::Bdd, holds: &M::Bdd) -> Result<bool, BddError> {
    let fails = m.not(holds)?;
    let bad = m.and(states, &fails)?;
    Ok(!m.is_false(&bad))
}

/// Breadth-first layers; each layer expands the smaller of frontier and
/// reached, or the recorded choice when `sources` is given.
pub fn replay<M: BddManager>(
    m: &mut M,
    problem: &Problem<M::Bdd>,
    options: &Options,
    sources: Option<&[bool]>,
) -> Result<Outcome, ReplayError> {
    let layers = match options.layers {
        Layers::Faithful if problem.retain_layers => Layers::Retain,
        Layers::Faithful => Layers::Drop,
        other => other,
    };
    let mut retained = Vec::new();
    let mut outcome = Outcome::default();
    let mut reached = problem.initial.clone();
    let mut frontier = problem.initial.clone();
    let mut last = problem.initial.clone();
    while !m.is_false(&frontier) {
        match layers {
            Layers::Retain => retained.push(frontier.clone()),
            Layers::Export => {
                let nodes = m.export_nodes(&problem.all, &[&frontier])?;
                outcome.exported.push(ExportedLayer::new(&nodes)?);
            }
            Layers::Faithful | Layers::Drop => {}
        }
        let started = Instant::now();
        for (name, holds) in &problem.layer_checks {
            if violates(m, &frontier, holds)? {
                outcome.verdict = "violation";
                outcome.check = Some(name.clone());
                outcome.depth = outcome.iterations.len() + 1;
                return Ok(outcome);
            }
        }
        outcome.check_seconds += started.elapsed().as_secs_f64();
        let mut source = m.and(&frontier, &problem.constraint)?;
        let admitted = m.and(&reached, &problem.constraint)?;
        let started = Instant::now();
        let (source_nodes, admitted_nodes) = (m.dag_size(&source)?, m.dag_size(&admitted)?);
        let use_reached = match sources {
            None => admitted_nodes < source_nodes,
            Some(recorded) => *recorded
                .get(outcome.iterations.len())
                .ok_or_else(|| invalid("more layers than the fixture recorded"))?,
        };
        outcome.iterations.push(Iteration {
            frontier_nodes: m.dag_size(&frontier)?,
            reached_nodes: m.dag_size(&reached)?,
            source: if use_reached { "reached" } else { "frontier" }.to_owned(),
            source_nodes: if use_reached {
                admitted_nodes
            } else {
                source_nodes
            },
        });
        outcome.size_seconds += started.elapsed().as_secs_f64();
        if use_reached {
            source = admitted;
        } else {
            drop(admitted);
        }
        let started = Instant::now();
        let successors = m.image(&source, &problem.actions, options.threads)?;
        outcome.image_seconds += started.elapsed().as_secs_f64();
        drop(source);
        let unseen = m.not(&reached)?;
        last = std::mem::replace(&mut frontier, m.and(&successors, &unseen)?);
        reached = m.or(&reached, &frontier)?;
    }
    let final_states = m.and(&reached, &problem.constraint)?;
    for (name, holds) in &problem.final_checks {
        if violates(m, &final_states, holds)? {
            outcome.verdict = "violation";
            outcome.check = Some(name.clone());
            outcome.depth = outcome.iterations.len();
            return Ok(outcome);
        }
    }
    let last_admitted = m.and(&last, &problem.constraint)?;
    // No layer at all when the initial set is empty: the depth is still 1.
    let empty_last = usize::from(m.is_false(&last_admitted));
    outcome.depth = outcome.iterations.len().saturating_sub(empty_last).max(1);
    outcome.reachable_bdd_nodes = Some(m.dag_size(&final_states)?);

    count(m, problem, &final_states, &mut outcome)?;
    // The engine holds its layers until the check returns.
    drop(retained);
    Ok(outcome)
}

/// Distinct and generated states by Burnside's lemma over the symmetry
/// group's fixed-point equations.
fn count<M: BddManager>(
    m: &mut M,
    problem: &Problem<M::Bdd>,
    final_states: &M::Bdd,
    outcome: &mut Outcome,
) -> Result<(), ReplayError> {
    let started = Instant::now();
    let (mut distinct, mut generated) = (BigUint::zero(), BigUint::zero());
    for equations in &problem.permutations {
        let mut subset = final_states.clone();
        for equation in equations {
            subset = m.and(&subset, equation)?;
            if m.is_false(&subset) {
                break;
            }
        }
        distinct += m.sat_count(&subset, &problem.current)?;
        for guard in &problem.count_guards {
            let enabled = m.and(&subset, guard)?;
            generated += m.sat_count(&enabled, &problem.current)?;
        }
    }
    let group = BigUint::from(problem.permutations.len());
    if group.is_zero() || !(&distinct % &group).is_zero() || !(&generated % &group).is_zero() {
        return Err(invalid("incomplete symmetry orbit"));
    }
    outcome.verdict = "success";
    outcome.distinct = Some(distinct / &group);
    outcome.generated = Some(&problem.initial_generated + generated / &group);
    outcome.count_seconds = started.elapsed().as_secs_f64();
    Ok(())
}

impl Expected {
    /// Names of the expected fields `outcome` failed to reproduce.
    pub fn mismatches(&self, outcome: &Outcome) -> Vec<&'static str> {
        let number = |text: &Option<String>| text.as_ref().and_then(|text| text.parse().ok());
        let mut wrong = Vec::new();
        if self.verdict != outcome.verdict {
            wrong.push("verdict");
        }
        if self.check.is_some() && self.check != outcome.check {
            wrong.push("check");
        }
        if self.depth != outcome.depth {
            wrong.push("depth");
        }
        if self.reachable_bdd_nodes.is_some()
            && self.reachable_bdd_nodes != outcome.reachable_bdd_nodes
        {
            wrong.push("reachable_bdd_nodes");
        }
        if self.iterations != outcome.iterations {
            wrong.push("iterations");
        }
        if self.distinct.is_some() && number(&self.distinct) != outcome.distinct {
            wrong.push("distinct");
        }
        if self.generated.is_some() && number(&self.generated) != outcome.generated {
            wrong.push("generated");
        }
        wrong
    }
}
