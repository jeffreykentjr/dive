//! The whole-values model and its search.
//!
//! [`bind`] is `FiniteValueModel.__init__`: it checks that the document is
//! a plain `INIT`/`NEXT` safety question, infers each variable's alphabet
//! and gives the variable `ceil(log2(size))` bits of a manager of its own,
//! named `v<variable>b<position>`. [`step`] is `check`: a breadth-first
//! search ([`check_values`]) with the successor obligations, the
//! invariants and deadlock checked on every layer, and a counterexample
//! candidate when one fails. [`check_values`] also checks one cell of the
//! state space, a set of variables held at fixed values; leaving the cell
//! is the obligation `partition changed`. [`fixture`] exports the bound
//! problem as the body of a `dive-symbolic-replay-v1` document.
//!
//! Ported from `scripts/symbolic/finite_values.py` (`FiniteValueModel`:
//! `__init__`, `check`, `check_values`, `decode`; `supported_configuration`
//! is in [`layout`](super::layout)), `engine.py` (`witness`, `image`) and
//! `export_replay.py` (`whole_problem`, `Encoder`, `encode`). [`recheck`] is
//! `recheck_invariants`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Arc;

use dive_bdd::{BddNode, ImageAction, Var};
use dive_ir::{ExprId, Ir};
use num_bigint::BigUint;

use super::branches::{self, Action, Checks};
use super::eval::{self, Choices};
use super::layout::supported_configuration;
use super::value::{self, WValue};
use crate::bdd::{Bdd, Bit, Manager};
use crate::error::{Error, require};
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::ordered::OrderedMap;
use crate::probe::{self, Probe};
use crate::pyjson::Json;
use crate::report::{Count, Ending, Row};
use crate::witness::{MISSING_PREDECESSOR, StateValues, Trace};

/// The most state bits a whole-values layout may have.
pub const MAX_BITS: usize = 512;

/// The `encoding` of a whole-values row.
pub const ENCODING: &str = "whole-values";

/// The invariant names the model's own obligations take.
const RESERVED: [&str; 3] = ["deadlock", "partition changed", branches::INVALID];

/// A model over whole values. It has a manager of its own.
pub struct Model {
    state: Box<State>,
}

impl Model {
    /// The model's state.
    #[must_use]
    pub fn state(&self) -> &State {
        &self.state
    }

    /// The model's state, for the engine's functions.
    pub fn state_mut(&mut self) -> &mut State {
        &mut self.state
    }
}

/// What a whole-values model holds: the fields of `FiniteValueModel`.
pub struct State {
    /// The document.
    pub(crate) doc: SymbolicInput,
    /// Its specification.
    pub(crate) ir: Arc<Ir>,
    /// The model's manager.
    pub(crate) manager: Manager,
    /// The session's limits.
    pub(crate) limits: Limits,
    /// The state variables' names, by variable.
    pub(crate) names: Vec<String>,
    /// The layout invariant's expression.
    pub(crate) layout_expr: ExprId,
    /// While `Init` is checked, the variables bound so far: a read of any
    /// other is refused.
    pub(crate) bound_reads: Option<BTreeSet<usize>>,
    /// Each variable's alphabet in code order, by variable in the order
    /// the layout first names them.
    pub(crate) domains: OrderedMap<usize, Vec<WValue>>,
    /// Each variable's bits, least significant first.
    pub(crate) bits: BTreeMap<usize, Vec<Bit>>,
    /// The bit names in allocation order.
    pub(crate) variables: Vec<String>,
    /// The variable of each bit.
    pub(crate) groups: Vec<usize>,
    /// Each variable's value over its bits: one code per alphabet member.
    pub(crate) values: BTreeMap<usize, Rc<Choices>>,
    /// The states whose every variable holds a member of its alphabet.
    pub(crate) valid: Bdd,
    /// Sources at which a primed assignment has no value.
    pub(crate) partial_rhs: Bdd,
    /// The reached states and the row of a retained successful search.
    pub(crate) completed: Option<(Bdd, Row)>,
    /// The evaluator's nesting.
    pub(crate) depth: usize,
}

impl State {
    /// The state bits in allocation order.
    fn all_bits(&self) -> Vec<Bit> {
        (0..u32::try_from(self.variables.len()).unwrap_or(u32::MAX))
            .map(Bit)
            .collect()
    }

    /// The bit names in allocation order: `v<variable>b<position>`.
    #[must_use]
    pub fn variables(&self) -> &[String] {
        &self.variables
    }

    /// Each variable's alphabet, in code order, by variable index.
    #[must_use]
    pub fn alphabets(&self) -> BTreeMap<usize, &[WValue]> {
        self.domains
            .iter()
            .map(|(index, domain)| (*index, domain.as_slice()))
            .collect()
    }

    /// The state variables' names, by variable index.
    #[must_use]
    pub fn names(&self) -> &[String] {
        &self.names
    }

    /// The model's manager.
    #[must_use]
    pub fn manager(&self) -> &Manager {
        &self.manager
    }

    /// Python's `state_count`: the states of `root` over the model's bits.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a function over other bits.
    pub fn state_count(&self, root: &Bdd) -> Result<BigUint, Error> {
        self.manager.sat_count(root, &self.all_bits())
    }
}

/// The number of bits an alphabet of `size` members takes:
/// `max(1, (size - 1).bit_length())`.
fn width(size: usize) -> usize {
    match size.checked_sub(1) {
        None | Some(0) => 1,
        Some(top) => top.bit_width() as usize,
    }
}

/// Binds `input` over the layout `layout`.
///
/// # Errors
///
/// The refusals of `FiniteValueModel.__init__`, a stop, or an
/// evaluation's refusal.
pub fn bind(
    input: &SymbolicInput,
    layout: ExprId,
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<Model, Error> {
    probe.begin("whole");
    probe.stage("whole.alphabets");
    let model = match build(input, layout, limits) {
        Ok(model) => model,
        Err(error) => {
            probe.failed(&error);
            return Err(error);
        }
    };
    probe::whole::alphabets(&model, probe)?;
    probe.stage("variables");
    probe::whole::variables(&model, probe)?;
    probe.stage("init");
    Ok(Model {
        state: Box::new(model),
    })
}

/// `check_property_names`: no invariant takes the name of one of the
/// model's own obligations.
fn check_property_names(input: &SymbolicInput) -> Result<(), Error> {
    require(
        !input
            .invariants
            .iter()
            .any(|invariant| RESERVED.contains(&invariant.name.as_str())),
        "ambiguous invariant name",
    )
}

fn build(input: &SymbolicInput, layout: ExprId, limits: &Limits) -> Result<State, Error> {
    require(
        supported_configuration(input),
        "expected finite INIT/NEXT safety configuration",
    )?;
    let ir = Arc::clone(&input.ir);
    let names: Vec<String> = ir
        .vars()
        .iter()
        .map(|&decl| ir.decl(decl).name.clone())
        .collect();
    let distinct: BTreeSet<&String> = names.iter().collect();
    require(
        distinct.len() == names.len(),
        "ambiguous state variable names",
    )?;
    check_property_names(input)?;
    // Layout inference evaluates ground domains before any variable has a
    // bit, in a manager with none.
    let inference = Manager::with_bits(Vec::<String>::new(), limits)?;
    let valid = inference.constant(true);
    let partial_rhs = inference.constant(false);
    let mut model = State {
        doc: input.clone(),
        ir,
        manager: inference,
        limits: limits.clone(),
        names,
        layout_expr: layout,
        bound_reads: None,
        domains: OrderedMap::new(),
        bits: BTreeMap::new(),
        variables: Vec::new(),
        groups: Vec::new(),
        values: BTreeMap::new(),
        valid,
        partial_rhs,
        completed: None,
        depth: 0,
    };
    let domains = value::infer_alphabets(&mut model)?;
    let sorted: BTreeMap<usize, Vec<WValue>> = domains
        .iter()
        .map(|(index, domain)| (*index, domain.clone()))
        .collect();
    let total: usize = sorted.values().map(|domain| width(domain.len())).sum();
    require(total <= MAX_BITS, "whole-value layout exceeds 512 bits")?;
    for domain in domains.values() {
        value::Comparison::default().admit(domain)?;
    }
    let mut variables = Vec::with_capacity(total);
    let mut groups = Vec::with_capacity(total);
    for (index, domain) in &sorted {
        for position in 0..width(domain.len()) {
            variables.push(format!("v{index}b{position}"));
            groups.push(*index);
        }
    }
    let mut manager = Manager::with_bits(variables.clone(), limits)?;
    let mut bits = BTreeMap::new();
    let mut values = BTreeMap::new();
    let mut next = 0_u32;
    for (index, domain) in &sorted {
        let mine: Vec<Bit> = (0..width(domain.len()))
            .map(|_| {
                let bit = Bit(next);
                next += 1;
                bit
            })
            .collect();
        let functions: Vec<Bdd> = mine
            .iter()
            .map(|&bit| manager.current(bit))
            .collect::<Result<_, _>>()?;
        let mut choices = Choices::new();
        for (ordinal, member) in domain.iter().enumerate() {
            manager.check()?;
            let code = u64::try_from(ordinal).map_err(|_| Error::Bug("a code".to_owned()))?;
            choices.insert(member.clone(), manager.encoding(&functions, code)?);
        }
        bits.insert(*index, mine);
        values.insert(*index, Rc::new(choices));
    }
    let mut valid = manager.constant(true);
    for choices in values.values() {
        let any = manager.any(choices.values())?;
        valid = manager.and(&valid, &any)?;
    }
    model.partial_rhs = manager.constant(false);
    model.manager = manager;
    model.domains = domains;
    model.bits = bits;
    model.variables = variables;
    model.groups = groups;
    model.values = values;
    model.valid = valid;
    Ok(model)
}

/// What [`check_values`] found.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Checked {
    /// The search closed without a failed obligation.
    Closed {
        /// The reached states, when the caller retains them and no value
        /// is fixed.
        reached: Option<Bdd>,
        /// Initial states.
        initial: BigUint,
        /// Distinct states reached.
        distinct: BigUint,
        /// Generated states, initial ones included.
        generated: BigUint,
        /// The number of layers.
        depth: usize,
        /// The nodes of the reached set.
        bdd_nodes: usize,
        /// The state bits.
        encoding_bits: usize,
        /// The actions of `Next`.
        action_witnesses: usize,
        /// The configured invariants.
        invariants: Vec<String>,
        /// Whether deadlock was checked.
        checked_deadlock: bool,
    },
    /// An invariant or deadlock fails in a reached state.
    Violated {
        /// The layer of the failure.
        depth: usize,
        /// The configured invariants.
        invariants: Vec<String>,
        /// Whether deadlock was checked.
        checked_deadlock: bool,
        /// What failed.
        ending: Ending,
        /// The counterexample candidate.
        trace: Trace,
    },
}

impl Checked {
    /// The result as `check_values` returns it, without `reached`: the
    /// keys in the Python engine's order.
    #[must_use]
    pub fn to_json(&self) -> Json {
        let names = |invariants: &[String]| {
            Json::Array(
                invariants
                    .iter()
                    .map(|name| Json::from(name.as_str()))
                    .collect(),
            )
        };
        match self {
            Self::Closed {
                initial,
                distinct,
                generated,
                depth,
                bdd_nodes,
                encoding_bits,
                action_witnesses,
                invariants,
                checked_deadlock,
                ..
            } => Json::object([
                ("initial", Json::from(Count(initial.clone()))),
                ("distinct", Json::from(Count(distinct.clone()))),
                ("generated", Json::from(Count(generated.clone()))),
                ("depth", Json::from(*depth)),
                ("bdd_nodes", Json::from(*bdd_nodes)),
                ("encoding_bits", Json::from(*encoding_bits)),
                ("action_witnesses", Json::from(*action_witnesses)),
                ("invariants", names(invariants)),
                ("checked_deadlock", Json::from(*checked_deadlock)),
                ("closed", Json::from(true)),
            ]),
            Self::Violated {
                depth,
                invariants,
                checked_deadlock,
                ending,
                trace,
            } => Json::object([
                ("closed", Json::from(false)),
                ("depth", Json::from(*depth)),
                ("invariants", names(invariants)),
                ("checked_deadlock", Json::from(*checked_deadlock)),
                ("ending", ending.to_json()),
                ("trace", trace.to_json()),
            ]),
        }
    }
}

/// Checks the model from scratch, its search kept to the cell where each
/// variable of `fixed` holds the value beside it. With `keep_trace`, a
/// failed invariant or deadlock inside the cell is a counterexample
/// candidate; without it, or outside the cell, the search refuses. With
/// `retain` and no fixed value, the reached states are returned.
///
/// # Errors
///
/// The refusal `obligation failed at BFS depth <d>: <names>`, a refusal
/// of the initial states, the actions or a witness, a stop, or a refusal
/// for a fixed value outside its variable's alphabet.
pub fn check_values(
    model: &mut Model,
    fixed_values: &[(usize, WValue)],
    keep_trace: bool,
    retain: bool,
    probe: &mut dyn Probe,
) -> Result<(Checked, Vec<Bdd>), Error> {
    check_state(model.state_mut(), fixed_values, keep_trace, retain, probe)
}

#[allow(
    clippy::too_many_lines,
    reason = "one function, step for step with finite_values.py's check_values"
)]
fn check_state(
    model: &mut State,
    fixed_values: &[(usize, WValue)],
    keep_trace: bool,
    retain: bool,
    probe: &mut dyn Probe,
) -> Result<(Checked, Vec<Bdd>), Error> {
    let mut fixed = model.manager.constant(true);
    for (index, member) in fixed_values {
        let code = model
            .values
            .get(index)
            .and_then(|choices| choices.get(member))
            .cloned()
            .ok_or_else(|| {
                Error::refusal(format!(
                    "fixed value outside the alphabet of {}",
                    model.names.get(*index).map_or("a variable", String::as_str)
                ))
            })?;
        fixed = model.manager.and(&fixed, &code)?;
    }
    let initial = branches::initial_states(model, &fixed)?;
    probe::whole::init(&mut model.manager, probe, &initial)?;
    probe.stage("effects");
    let mut reached = initial.clone();
    let mut frontier = initial;
    let initial_count = model.state_count(&frontier)?;
    let (actions, obligations) = branches::successor_obligations(model)?;
    probe::whole::obligations(&mut model.manager, probe, &actions, &obligations)?;
    probe.stage("layer");
    // Preserve the original evaluation and diagnostic order.
    let mut obligations = obligations.into_iter();
    let invalid = obligations
        .next()
        .ok_or_else(|| Error::Bug("no successor obligation".to_owned()))?;
    let invalid_rhs = model.manager.not(&invalid.1)?;
    let deadlock: Vec<(String, Bdd)> = obligations.collect();
    let mut checks = vec![invalid];
    let invariants = model.doc.invariants.clone();
    for invariant in &invariants {
        checks.push((
            invariant.name.clone(),
            eval::predicate(model, invariant.expr)?,
        ));
    }
    checks.extend(deadlock);
    checks.push(("partition changed".to_owned(), fixed.clone()));
    let admissible = model
        .manager
        .conjunction(checks.iter().map(|(_, test)| test))?;
    let names: Vec<String> = invariants
        .iter()
        .map(|invariant| invariant.name.clone())
        .collect();
    let checked_deadlock = model.doc.check_deadlock;
    let images: Vec<ImageAction<Bdd>> = actions.iter().map(|action| action.image.clone()).collect();
    let mut layers = Vec::new();
    let mut depth = 0;
    while !model.manager.is_false(&frontier) {
        model.limits.check()?;
        depth += 1;
        if keep_trace {
            layers.push(frontier.clone());
        }
        let outside = model.manager.not(&admissible)?;
        let bad = model.manager.and(&frontier, &outside)?;
        if !model.manager.is_false(&bad) {
            let mut failed = Vec::new();
            for (name, test) in &checks {
                let fails = model.manager.not(test)?;
                let here = model.manager.and(&frontier, &fails)?;
                if !model.manager.is_false(&here) {
                    failed.push(name.clone());
                }
            }
            let left = model.manager.not(&fixed)?;
            let excluded = model.manager.or(&left, &invalid_rhs)?;
            let stray = model.manager.and(&frontier, &excluded)?;
            if keep_trace && model.manager.is_false(&stray) {
                let name = failed
                    .first()
                    .cloned()
                    .ok_or_else(|| Error::Bug("a failed layer without a name".to_owned()))?;
                let ending = if name == "deadlock" {
                    Ending::Deadlock
                } else {
                    Ending::Invariant { name: name.clone() }
                };
                // `dict(checks)[name]`: the last check with that name.
                let test = checks
                    .iter()
                    .rev()
                    .find(|(other, _)| *other == name)
                    .map(|(_, test)| test.clone())
                    .ok_or_else(|| Error::Bug("a failed check without a test".to_owned()))?;
                let fails = model.manager.not(&test)?;
                let target = model.manager.and(&frontier, &fails)?;
                let trace = witness(model, &images, &layers, &target, &ending)?;
                return Ok((
                    Checked::Violated {
                        depth,
                        invariants: names,
                        checked_deadlock,
                        ending,
                        trace,
                    },
                    layers,
                ));
            }
            return Err(Error::refusal(format!(
                "obligation failed at BFS depth {depth}: {}",
                failed.join(", ")
            )));
        }
        let sources = if model.manager.dag_size(&reached)? < model.manager.dag_size(&frontier)? {
            reached.clone()
        } else {
            frontier.clone()
        };
        let successors = model.manager.image(&sources, &images, 1)?;
        let fresh = model.manager.not(&reached)?;
        frontier = model.manager.and(&successors, &fresh)?;
        reached = model.manager.or(&reached, &frontier)?;
    }
    let distinct = model.state_count(&reached)?;
    let mut generated = initial_count.clone();
    for action in &actions {
        let enabled = model.manager.and(&reached, &action.image.guard)?;
        generated += model.state_count(&enabled)?;
    }
    let bdd_nodes = model.manager.dag_size(&reached)?;
    Ok((
        Checked::Closed {
            reached: (retain && fixed_values.is_empty()).then_some(reached),
            initial: initial_count,
            distinct,
            generated,
            depth,
            bdd_nodes,
            encoding_bits: model.variables.len(),
            action_witnesses: actions.len(),
            invariants: names,
            checked_deadlock,
        },
        layers,
    ))
}

/// `decode`: the values of the state at `point`, by variable name in
/// declaration order.
fn decode(model: &State, point: &[bool]) -> Result<StateValues, Error> {
    let mut values = StateValues::new();
    for (index, name) in model.names.iter().enumerate() {
        let bits = model
            .bits
            .get(&index)
            .ok_or_else(|| Error::Bug("a variable without bits".to_owned()))?;
        let mut code = 0_usize;
        for (position, bit) in bits.iter().enumerate() {
            let set = usize::try_from(bit.0)
                .ok()
                .and_then(|at| point.get(at).copied())
                .ok_or_else(|| Error::Bug("a picked state without one of its bits".to_owned()))?;
            if set {
                code |= 1 << position;
            }
        }
        let member = model
            .domains
            .get(&index)
            .and_then(|domain| domain.get(code))
            .ok_or_else(|| Error::refusal("invalid encoded whole value in witness"))?;
        values.insert(name.clone(), member.concrete());
    }
    Ok(values)
}

/// `engine.py`'s `witness` over the model's actions, with a true
/// constraint.
fn witness(
    model: &mut State,
    actions: &[ImageAction<Bdd>],
    layers: &[Bdd],
    target: &Bdd,
    ending: &Ending,
) -> Result<Trace, Error> {
    let bits = model.all_bits();
    let mut target = target.clone();
    let mut path = Vec::with_capacity(layers.len());
    for depth in (0..layers.len()).rev() {
        let point = model
            .manager
            .pick(&target, &bits)?
            .ok_or_else(|| Error::Bug("an empty set of states to pick from".to_owned()))?;
        path.push(decode(model, &point)?);
        let Some(previous) = depth.checked_sub(1).and_then(|before| layers.get(before)) else {
            continue;
        };
        let literals: Vec<(Bit, bool)> = bits.iter().copied().zip(point).collect();
        let cube = model.manager.cube(&literals)?;
        for action in actions {
            let mut pred = cube.clone();
            for part in action.parts.iter().rev() {
                let back: Vec<(Var, Var)> =
                    part.rename.iter().map(|&(next, now)| (now, next)).collect();
                let primed = model.manager.rename(&pred, &back)?;
                let next: Vec<Var> = part.rename.iter().map(|&(next, _)| next).collect();
                pred = model.manager.and_exists(&primed, &part.relation, &next)?;
            }
            let enabled = model.manager.and(previous, &action.guard)?;
            target = model.manager.and(&enabled, &pred)?;
            if !model.manager.is_false(&target) {
                break;
            }
        }
        require(!model.manager.is_false(&target), MISSING_PREDECESSOR)?;
    }
    path.reverse();
    Ok(Trace {
        variables: model.names.clone(),
        states: path,
        ending: ending.clone(),
    })
}

/// Checks the model from scratch. With `retain`, the closure is kept for
/// a later revision or a predicate file.
///
/// # Errors
///
/// [`check_values`]'s.
pub fn step(
    model: &mut Model,
    retain: bool,
    probe: &mut dyn Probe,
) -> Result<(Row, Option<Trace>), Error> {
    let model = model.state_mut();
    let (checked, layers) = match check_state(model, &[], true, retain, probe) {
        Ok(checked) => checked,
        Err(error) => {
            probe.failed(&error);
            return Err(error);
        }
    };
    probe::whole::layers(&mut model.manager, probe, &layers)?;
    probe.stage("result");
    match checked {
        Checked::Closed {
            reached,
            initial,
            distinct,
            generated,
            depth,
            bdd_nodes,
            invariants,
            ..
        } => {
            let mut row = Row::new();
            row.insert("verdict", "success")
                .insert("distinct", Count(distinct))
                .insert("generated", Count(generated))
                .insert("depth", depth)
                .insert("reused", false)
                .insert("initial", Count(initial))
                .insert("reachable_bdd_nodes", bdd_nodes)
                .insert(
                    "invariants",
                    Json::Array(
                        invariants
                            .iter()
                            .map(|name| Json::from(name.as_str()))
                            .collect(),
                    ),
                )
                .insert("encoding", ENCODING);
            if retain && let Some(reached) = reached {
                model.completed = Some((reached, row.clone()));
            }
            Ok((row, None))
        }
        Checked::Violated {
            depth,
            ending,
            trace,
            ..
        } => {
            let mut row = Row::new();
            row.insert("verdict", ending.verdict())
                .insert("depth", depth)
                .insert("ending", ending.to_json())
                .insert("reused", false)
                .insert("encoding", ENCODING);
            Ok((row, Some(trace)))
        }
    }
}

/// `recheck_invariants`: discharges the invariants of an edited revision
/// over the previous revision's retained closure. `None` when there is no
/// retained closure, the layout is another one, the revision changed
/// anything besides its invariants, or one of them fails in a reached
/// state; a fresh search then answers, and finds the first violating
/// layer and its trace. Otherwise the previous row with `reused` true and
/// the new invariant names.
///
/// The probe sees a `whole` bind begin at `whole.checks`: a revision
/// answered here emits only its `retry` and its `result`.
///
/// # Errors
///
/// `ambiguous invariant name`, an invariant's refusal, or a stop.
pub fn recheck(
    previous: &mut Model,
    input: &SymbolicInput,
    layout: ExprId,
    probe: &mut dyn Probe,
) -> Result<Option<Row>, Error> {
    probe.begin("whole");
    probe.stage("whole.checks");
    let model = previous.state_mut();
    let Some((reached, mut row)) = model.completed.clone() else {
        return Ok(None);
    };
    if layout != model.layout_expr || !same_relation(&model.doc, input) {
        return Ok(None);
    }
    check_property_names(input)?;
    for invariant in &input.invariants {
        model.limits.check()?;
        let holds = eval::predicate(model, invariant.expr)?;
        let fails = model.manager.not(&holds)?;
        let bad = model.manager.and(&reached, &fails)?;
        if !model.manager.is_false(&bad) {
            // Fresh BFS supplies the first violating layer and replayable word.
            return Ok(None);
        }
    }
    row.insert("reused", true).insert(
        "invariants",
        Json::Array(
            input
                .invariants
                .iter()
                .map(|invariant| Json::from(invariant.name.as_str()))
                .collect(),
        ),
    );
    Ok(Some(row))
}

/// Whether two documents differ at most in their invariants: Python's
/// equal keys and equal values but for `invariants`.
fn same_relation(kept: &SymbolicInput, input: &SymbolicInput) -> bool {
    let SymbolicInput {
        assumptions,
        check_deadlock,
        constants,
        action_constraints,
        constraints,
        explicit_deadlock,
        format,
        init,
        invariants: _,
        ir,
        next,
        overrides,
        profile,
        specification,
        step_properties,
        symmetry,
    } = input;
    *assumptions == kept.assumptions
        && *check_deadlock == kept.check_deadlock
        && *constants == kept.constants
        && *constraints == kept.constraints
        && *action_constraints == kept.action_constraints
        && *explicit_deadlock == kept.explicit_deadlock
        && *format == kept.format
        && *init == kept.init
        && *next == kept.next
        && *overrides == kept.overrides
        && *profile == kept.profile
        && *specification == kept.specification
        && *step_properties == kept.step_properties
        && *symmetry == kept.symmetry
        && (Arc::ptr_eq(ir, &kept.ir) || **ir == *kept.ir)
}

/// The shared node list of every diagram of a fixture.
struct Encoder {
    ids: HashMap<Bdd, i64>,
    nodes: Vec<[i64; 3]>,
}

impl Encoder {
    fn regular(manager: &mut Manager, edge: &Bdd) -> Result<(Bdd, bool), Error> {
        if manager.is_complemented(edge)? {
            Ok((manager.not(edge)?, true))
        } else {
            Ok((edge.clone(), false))
        }
    }

    fn known(&self, manager: &mut Manager, edge: &Bdd) -> Result<i64, Error> {
        let (node, complemented) = Self::regular(manager, edge)?;
        let id = *self
            .ids
            .get(&node)
            .ok_or_else(|| Error::Bug("a fixture node was not numbered".to_owned()))?;
        Ok(if complemented { -id } else { id })
    }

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

/// A partition shared by content: its relation's reference and the levels
/// it quantifies and renames, each sorted.
type PartitionKey = (i64, Vec<u32>, Vec<(u32, u32)>);

/// The body of the replay fixture of the bound model, as
/// `export_replay.py`'s `whole_problem` and `encode` write it: `levels`,
/// `variables`, `initial`, `constraint`, `initial_generated`, `actions`,
/// `checks`, `count`, `partitions` and `nodes`.
///
/// # Errors
///
/// A refusal of the initial states or the actions, or a stop.
#[allow(
    clippy::too_many_lines,
    reason = "one function, key for key with export_replay.py's encode"
)]
pub fn fixture(model: &mut Model) -> Result<Json, Error> {
    let model = model.state_mut();
    let truth = model.manager.constant(true);
    let initial = branches::initial_states(model, &truth)?;
    let (actions, obligations): (Vec<Action>, Checks) = branches::successor_obligations(model)?;
    let mut obligations = obligations.into_iter();
    let invalid = obligations
        .next()
        .ok_or_else(|| Error::Bug("no successor obligation".to_owned()))?;
    let mut checks = vec![(invalid.0, "encoding", invalid.1)];
    let invariants = model.doc.invariants.clone();
    for invariant in &invariants {
        checks.push((
            invariant.name.clone(),
            "invariant",
            eval::predicate(model, invariant.expr)?,
        ));
    }
    for (name, holds) in obligations {
        checks.push((name, "deadlock", holds));
    }
    let initial_generated = model.state_count(&initial)?;
    let manager = &mut model.manager;
    let mut encoder = Encoder {
        ids: HashMap::from([(manager.constant(true), 1)]),
        nodes: Vec::new(),
    };
    let width = u32::try_from(model.variables.len()).map_err(|_| Error::Bug("width".to_owned()))?;
    let variables: Vec<Json> = model
        .variables
        .iter()
        .zip(0..width)
        .map(|(name, index)| {
            let bit = Bit(index);
            Json::object([
                ("name", Json::from(name.as_str())),
                ("current", Json::from(u64::from(bit.current().index()))),
                ("next", Json::from(u64::from(bit.next().index()))),
            ])
        })
        .collect();
    let initial = encoder.reference(manager, &initial)?;
    let constraint = encoder.reference(manager, &truth)?;
    let mut partitions: OrderedMap<PartitionKey, usize> = OrderedMap::new();
    let mut action_rows = Vec::with_capacity(actions.len());
    for action in &actions {
        let guard = encoder.reference(manager, &action.image.guard)?;
        let mut ids = Vec::with_capacity(action.image.parts.len());
        for part in &action.image.parts {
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
        action_rows.push(Json::object([
            ("guard", Json::from(guard)),
            ("count_guard", Json::from(guard)),
            ("partitions", Json::Array(ids)),
        ]));
    }
    let mut check_rows = Vec::with_capacity(checks.len());
    for (name, kind, holds) in &checks {
        let holds = encoder.reference(manager, holds)?;
        check_rows.push(Json::object([
            ("name", Json::from(name.as_str())),
            ("kind", Json::from(*kind)),
            ("when", Json::from("layer")),
            ("holds", Json::from(holds)),
        ]));
    }
    let level = |level: u32| Json::from(u64::from(level));
    let partition_rows: Vec<Json> = partitions
        .keys()
        .map(|(relation, quantify, rename)| {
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
                            .map(|&(source, target)| {
                                Json::Array(vec![level(source), level(target)])
                            })
                            .collect(),
                    ),
                ),
            ])
        })
        .collect();
    let nodes: Vec<Json> = encoder
        .nodes
        .iter()
        .map(|node| Json::Array(node.iter().map(|&value| Json::from(value)).collect()))
        .collect();
    Ok(Json::object([
        ("levels", Json::from(u64::from(width) * 2)),
        ("variables", Json::Array(variables)),
        ("initial", Json::from(initial)),
        ("constraint", Json::from(constraint)),
        (
            "initial_generated",
            Json::from(initial_generated.to_string()),
        ),
        ("actions", Json::Array(action_rows)),
        ("checks", Json::Array(check_rows)),
        (
            "count",
            Json::object([("permutations", Json::Array(vec![Json::Array(Vec::new())]))]),
        ),
        ("partitions", Json::Array(partition_rows)),
        ("nodes", Json::Array(nodes)),
    ]))
}
