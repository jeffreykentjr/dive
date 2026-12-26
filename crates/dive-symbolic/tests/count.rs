//! The manager session, exact counts and content identities against the
//! Python engine on CUDD, replayed without either.
//!
//! - `fixtures/cudd-counts.json` (a frozen record; its generator was removed with the Python engine):
//!   `FiniteRelation.state_count` and `FiniteRelation.counts` beyond 128 bits
//!   and around the 52-bit switch, with both identity hashes.
//! - `dive-bdd`'s `cudd-pins.json`: both identity hashes and the counts of
//!   every pinned function, rebuilt in the session's manager.
//! - `scripts/symbolic/fixtures/replay-tiny.json`: the reachable set of
//!   `ReplayTiny` and its Burnside counts, 7 distinct and 19 generated.
//! - `check_source.py`'s 90-variable control.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use dive_bdd::{BddManager, ImageAction, ImagePart, PredicateNode, PredicateNodes, Var};
use dive_symbolic::bdd::{Bdd, Bit, Manager, PAIRS};
use dive_symbolic::count::{self, Burnside, Identities};
use dive_symbolic::dialect::{self, Base};
use dive_symbolic::input::{InputFormat, SymbolicInput};
use dive_symbolic::model::{Cx, Model};
use dive_symbolic::{Error, Limits, StopReason};
use num_bigint::BigUint;
use proptest::prelude::*;
use serde::Deserialize;
use serde_json::Value;

const COUNTS: &str = include_str!("fixtures/cudd-counts.json");
const PINS: &str = include_str!("../../dive-bdd/tests/fixtures/cudd-pins.json");
const TINY: &str = include_str!("../../../scripts/symbolic/fixtures/replay-tiny.json");

fn big(text: &str) -> BigUint {
    text.parse().expect("a decimal count")
}

fn power(exponent: u32) -> BigUint {
    BigUint::from(1u8) << exponent
}

fn number(value: &Value) -> u32 {
    u32::try_from(value.as_u64().expect("a number")).expect("a small number")
}

fn levels(value: &Value) -> Vec<Var> {
    let levels = value.as_array().expect("levels");
    levels.iter().map(|level| Var::new(number(level))).collect()
}

/// The levels of a `[start, stop, step]` range.
fn range(value: &Value) -> Vec<Var> {
    let (first, end, stride) = (number(&value[0]), number(&value[1]), number(&value[2]));
    (first..end)
        .step_by(stride as usize)
        .map(Var::new)
        .collect()
}

fn variable(m: &mut Manager, var: Var) -> Result<Bdd, Error> {
    match Bit::of(var) {
        (bit, false) => m.current(bit),
        (bit, true) => m.next(bit),
    }
}

/// Runs a fixture program: one function per op. `place` maps a level of the
/// fixture's order to the session's variable.
fn build(m: &mut Manager, ops: &[Vec<Value>], place: fn(Var) -> Var) -> Result<Vec<Bdd>, Error> {
    let mut built: Vec<Bdd> = Vec::with_capacity(ops.len());
    for op in ops {
        let arg = |position: usize| -> &Bdd { &built[number(&op[position]) as usize] };
        let f = match op[0].as_str().expect("an op name") {
            "T" => m.constant(true),
            "v" => variable(m, place(Var::new(number(&op[1]))))?,
            "!" => m.not(arg(1))?,
            "&" => m.and(arg(1), arg(2))?,
            "|" => m.or(arg(1), arg(2))?,
            "^" => m.xor(arg(1), arg(2))?,
            "=" => m.equiv(arg(1), arg(2))?,
            "?" => m.ite(arg(1), arg(2), arg(3))?,
            "E" => {
                let vars: Vec<Var> = levels(&op[2]).into_iter().map(place).collect();
                m.exist(arg(1), &vars)?
            }
            "R" => {
                let pairs = op[2].as_array().expect("pairs");
                let pairs: Vec<(Var, Var)> = pairs
                    .iter()
                    .map(|pair| {
                        (
                            place(Var::new(number(&pair[0]))),
                            place(Var::new(number(&pair[1]))),
                        )
                    })
                    .collect();
                m.rename(arg(1), &pairs)?
            }
            "C" => {
                let value = number(&op[2]) == 1;
                let point: Vec<(Bit, bool)> = range(&op[1])
                    .into_iter()
                    .map(|var| {
                        let (bit, primed) = Bit::of(place(var));
                        assert!(!primed, "a cube over current bits");
                        (bit, value)
                    })
                    .collect();
                m.cube(&point)?
            }
            "P" => {
                let mut parity = m.constant(false);
                for var in range(&op[1]).into_iter().rev() {
                    let bit = variable(m, place(var))?;
                    parity = m.xor(&bit, &parity)?;
                }
                parity
            }
            other => panic!("unknown op {other}"),
        };
        built.push(f);
    }
    Ok(built)
}

fn bits(width: u32) -> Vec<Bit> {
    (0..width).map(Bit).collect()
}

#[derive(Deserialize)]
struct CountFixture {
    groups: Vec<CountGroup>,
}

#[derive(Deserialize)]
struct CountGroup {
    name: String,
    bits: u32,
    ops: Vec<Vec<Value>>,
    cases: Vec<CountCase>,
    orbits: Vec<OrbitCase>,
}

#[derive(Deserialize)]
struct CountCase {
    name: String,
    f: usize,
    width: u32,
    count: String,
    dag_size: usize,
    receipt: String,
    cache: String,
}

#[derive(Deserialize)]
struct OrbitCase {
    name: String,
    width: u32,
    states: usize,
    roles: Vec<Vec<u32>>,
    guards: Vec<usize>,
    symmetry: bool,
    initial_generated: String,
    distinct: String,
    generated: String,
}

/// `FiniteRelation.state_count` and both identities, at widths where a count
/// needs more than 128 bits and on either side of the 52-bit switch from
/// CUDD's floating-point count.
#[test]
fn wide_counts_and_identities_match_the_python_engine() -> Result<(), Error> {
    let fixture: CountFixture = serde_json::from_str(COUNTS).expect("fixture");
    let (mut cases, mut beyond_u128) = (0, 0);
    for group in &fixture.groups {
        assert!(group.bits <= PAIRS, "{}", group.name);
        let mut m = Manager::new(&Limits::default())?;
        let functions = build(&mut m, &group.ops, |var| var)?;
        let (mut receipts, mut caches) = (Identities::receipt(), Identities::cache());
        for case in &group.cases {
            let at = format!("{}/{}", group.name, case.name);
            let f = &functions[case.f];
            let expected = big(&case.count);
            assert_eq!(count::states(&m, f, &bits(case.width))?, expected, "{at}");
            assert_eq!(m.dag_size(f)?, case.dag_size, "{at}: dag_size");
            assert_eq!(receipts.hex(&mut m, f)?, case.receipt, "{at}: receipt");
            assert_eq!(caches.hex(&mut m, f)?, case.cache, "{at}: cache");
            cases += 1;
            beyond_u128 += usize::from(expected.bits() > 128);
        }
    }
    assert_eq!(cases, 69);
    assert!(beyond_u128 >= 50, "{beyond_u128} counts beyond 128 bits");
    Ok(())
}

/// `FiniteRelation.counts` with index symmetry over wide roles.
#[test]
fn wide_orbit_counts_match_the_python_engine() -> Result<(), Error> {
    let fixture: CountFixture = serde_json::from_str(COUNTS).expect("fixture");
    let mut orbits = 0;
    for group in &fixture.groups {
        let mut m = Manager::new(&Limits::default())?;
        let functions = build(&mut m, &group.ops, |var| var)?;
        for case in &group.orbits {
            let at = format!("{}/{}", group.name, case.name);
            let roles: Vec<Vec<Bit>> = case
                .roles
                .iter()
                .map(|role| role.iter().copied().map(Bit).collect())
                .collect();
            let guards: Vec<&Bdd> = case.guards.iter().map(|&guard| &functions[guard]).collect();
            let counts = count::orbit_counts(
                &mut m,
                &bits(case.width),
                &roles,
                &guards,
                &functions[case.states],
                case.symmetry,
                &big(&case.initial_generated),
            )?;
            assert_eq!(counts.distinct, big(&case.distinct), "{at}: distinct");
            assert_eq!(counts.generated, big(&case.generated), "{at}: generated");
            orbits += 1;
        }
    }
    assert_eq!(orbits, 13);
    Ok(())
}

/// `check_source.py`'s control: free skipped levels, interleaved next-state
/// bits, a complemented edge, and an excluded singleton that float rounding
/// would lose. The script declares its bits last name first.
#[test]
fn ninety_variable_control() -> Result<(), Error> {
    let order: Vec<String> = (0..90).rev().map(|index| format!("s{index}")).collect();
    let mut m = Manager::with_bits(order, &Limits::default())?;
    let named = |index: u32| Bit(89 - index);
    assert_eq!(m.name(named(87).current()), Some("s87"));
    assert_eq!(m.name(named(87).next()), Some("s87_next"));
    let all = bits(90);

    let zero: Vec<(Bit, bool)> = all.iter().map(|&bit| (bit, false)).collect();
    let cube = m.cube(&zero)?;
    let rest = m.not(&cube)?;
    assert_eq!(count::states(&m, &rest, &all)?, power(90) - 1u8);

    let (a, b) = (m.current(named(1))?, m.current(named(87))?);
    let not_a = m.not(&a)?;
    let implies = m.or(&not_a, &b)?;
    assert_eq!(count::states(&m, &implies, &all)?, BigUint::from(3u8) << 88);
    assert_eq!(count::states(&m, &m.constant(true), &all)?, power(90));
    assert_eq!(
        count::states(&m, &m.constant(false), &all)?,
        BigUint::default()
    );

    // A next-state bit is not a state: the count refuses it.
    let primed = m.next(named(1))?;
    assert!(matches!(
        count::states(&m, &primed, &all),
        Err(Error::Bug(_))
    ));
    Ok(())
}

#[derive(Deserialize)]
struct Pins {
    groups: Vec<PinGroup>,
}

#[derive(Deserialize)]
struct PinGroup {
    name: String,
    order: Vec<String>,
    ops: Vec<Vec<Value>>,
    cases: Vec<PinCase>,
}

#[derive(Deserialize)]
struct PinCase {
    name: String,
    f: usize,
    care: Vec<u32>,
    dag_size: usize,
    support: Vec<u32>,
    count: String,
    pick: Option<String>,
    receipt: String,
    cache: String,
}

/// Every function F2 pinned against CUDD, rebuilt in the session's manager:
/// same node counts, supports, counts, picks and both identities. The groups
/// that declare `b0, b1, ...` alone sit on the current-state bits here; the
/// twins in between change no diagram.
#[test]
fn identities_and_counts_match_the_cudd_pins() -> Result<(), Error> {
    let pins: Pins = serde_json::from_str(PINS).expect("fixture");
    assert_eq!(pins.groups.len(), 7);
    let mut counted = 0;
    for group in &pins.groups {
        let interleaved = group.order.get(1).is_some_and(|name| name == "b0_next");
        let place: fn(Var) -> Var = if interleaved {
            |var| var
        } else {
            |var| Bit(var.index()).current()
        };
        let mut m = Manager::new(&Limits::default())?;
        for (level, name) in group.order.iter().enumerate() {
            let var = place(Var::new(u32::try_from(level).expect("a level")));
            assert_eq!(m.name(var), Some(name.as_str()), "{}", group.name);
        }
        let functions = build(&mut m, &group.ops, place)?;
        let (mut receipts, mut caches) = (Identities::receipt(), Identities::cache());
        for case in &group.cases {
            let at = format!("{}/{}", group.name, case.name);
            let f = &functions[case.f];
            assert_eq!(m.dag_size(f)?, case.dag_size, "{at}: dag_size");
            let support: Vec<Var> = case
                .support
                .iter()
                .map(|&level| place(Var::new(level)))
                .collect();
            assert_eq!(m.support(f)?, support, "{at}: support");
            assert_eq!(receipts.hex(&mut m, f)?, case.receipt, "{at}: receipt");
            assert_eq!(caches.hex(&mut m, f)?, case.cache, "{at}: cache");

            // Counts and picks are over state bits; a care list with a twin
            // in it is dive-bdd's own business.
            let care: Vec<(Bit, bool)> = case
                .care
                .iter()
                .map(|&level| Bit::of(place(Var::new(level))))
                .collect();
            if care.iter().any(|&(_, primed)| primed) {
                continue;
            }
            let care: Vec<Bit> = care.into_iter().map(|(bit, _)| bit).collect();
            assert_eq!(
                count::states(&m, f, &care)?,
                big(&case.count),
                "{at}: count"
            );
            let pick = m.pick(f, &care)?.map(|point| {
                point
                    .into_iter()
                    .map(|value| if value { '1' } else { '0' })
                    .collect::<String>()
            });
            assert_eq!(pick, case.pick, "{at}: pick");
            counted += 1;
        }
    }
    assert!(counted >= 100, "{counted} cases over state bits");
    Ok(())
}

#[derive(Deserialize)]
struct Replay {
    levels: u32,
    variables: Vec<ReplayVariable>,
    initial: i64,
    constraint: i64,
    initial_generated: String,
    actions: Vec<ReplayAction>,
    count: ReplayCount,
    partitions: Vec<ReplayPart>,
    expected: ReplayExpected,
    nodes: Vec<(u32, i64, i64)>,
}

#[derive(Deserialize)]
struct ReplayVariable {
    name: String,
    current: u32,
    next: u32,
}

#[derive(Deserialize)]
struct ReplayAction {
    guard: i64,
    count_guard: i64,
    partitions: Vec<usize>,
}

#[derive(Deserialize)]
struct ReplayCount {
    permutations: Vec<Vec<i64>>,
}

#[derive(Deserialize)]
struct ReplayPart {
    relation: i64,
    quantify: Vec<u32>,
    rename: Vec<(u32, u32)>,
}

#[derive(Deserialize)]
struct ReplayExpected {
    distinct: String,
    generated: String,
    reachable_bdd_nodes: usize,
}

/// `ReplayTiny` as the Python engine bound it, and its admitted reachable
/// states.
struct Tiny {
    replay: Replay,
    /// One diagram per node reference of the fixture, by reference.
    diagrams: BTreeMap<i64, Bdd>,
    reached: Bdd,
}

impl Tiny {
    fn load(m: &mut Manager) -> Result<Self, Error> {
        let replay: Replay = serde_json::from_str(TINY).expect("fixture");
        for (index, variable) in replay.variables.iter().enumerate() {
            let bit = Bit(u32::try_from(index).expect("a bit"));
            assert_eq!(m.name(bit.current()), Some(variable.name.as_str()));
            assert_eq!(bit.current().index(), variable.current);
            assert_eq!(bit.next().index(), variable.next);
        }
        let mut wanted = vec![replay.initial, replay.constraint];
        for action in &replay.actions {
            wanted.extend([action.guard, action.count_guard]);
        }
        wanted.extend(replay.partitions.iter().map(|part| part.relation));
        wanted.extend(replay.count.permutations.iter().flatten());
        let all: Vec<Var> = (0..replay.levels).map(Var::new).collect();
        let nodes = PredicateNodes {
            nodes: replay
                .nodes
                .iter()
                .map(|&(bit, low, high)| PredicateNode { bit, low, high })
                .collect(),
            roots: wanted.clone(),
        };
        let imported = m.native_mut().import_nodes(&all, &nodes)?;
        let diagrams: BTreeMap<i64, Bdd> = wanted.into_iter().zip(imported).collect();

        let actions: Vec<ImageAction<Bdd>> = replay
            .actions
            .iter()
            .map(|action| ImageAction {
                guard: diagrams[&action.guard].clone(),
                parts: action
                    .partitions
                    .iter()
                    .map(|&part| {
                        let part = &replay.partitions[part];
                        ImagePart {
                            relation: diagrams[&part.relation].clone(),
                            quantify: part.quantify.iter().copied().map(Var::new).collect(),
                            rename: part
                                .rename
                                .iter()
                                .map(|&(from, to)| (Var::new(from), Var::new(to)))
                                .collect(),
                        }
                    })
                    .collect(),
            })
            .collect();
        let constraint = &diagrams[&replay.constraint];
        let mut reached = diagrams[&replay.initial].clone();
        let mut frontier = reached.clone();
        while !m.is_false(&frontier) {
            let source = m.and(&frontier, constraint)?;
            let successors = m.image(&source, &actions, 1)?;
            let unseen = m.not(&reached)?;
            frontier = m.and(&successors, &unseen)?;
            reached = m.or(&reached, &frontier)?;
        }
        let reached = m.and(&reached, constraint)?;
        assert_eq!(m.dag_size(&reached)?, replay.expected.reachable_bdd_nodes);
        Ok(Self {
            replay,
            diagrams,
            reached,
        })
    }

    fn guards(&self) -> Vec<&Bdd> {
        let guards = self.replay.actions.iter();
        guards
            .map(|action| &self.diagrams[&action.count_guard])
            .collect()
    }

    /// `state[p]` takes two bits and `done` one, process after process.
    fn roles() -> Vec<Vec<Bit>> {
        (0..3)
            .map(|process| (0..3).map(|slot| Bit(3 * process + slot)).collect())
            .collect()
    }
}

/// Burnside over the fixed-point sets the Python engine exported, one per
/// permutation of the three processes.
#[test]
fn replay_tiny_permutation_lists_give_7_and_19() -> Result<(), Error> {
    let mut m = Manager::new(&Limits::default())?;
    let tiny = Tiny::load(&mut m)?;
    assert_eq!(tiny.replay.count.permutations.len(), 6);
    let mut sums = Burnside::default();
    for equations in &tiny.replay.count.permutations {
        let mut subset = tiny.reached.clone();
        for equation in equations {
            subset = m.and(&subset, &tiny.diagrams[equation])?;
        }
        sums.add(&mut m, &bits(9), &subset, &tiny.guards())?;
    }
    let counts = sums.finish(&big(&tiny.replay.initial_generated))?;
    assert_eq!(counts.distinct, big(&tiny.replay.expected.distinct));
    assert_eq!(counts.generated, big(&tiny.replay.expected.generated));
    assert_eq!(
        (counts.distinct, counts.generated),
        (7u8.into(), 19u8.into())
    );
    Ok(())
}

/// The same counts from the roles alone: the fixed-point sets are built
/// here, and they are the exported ones.
#[test]
fn replay_tiny_roles_give_7_and_19() -> Result<(), Error> {
    let mut m = Manager::new(&Limits::default())?;
    let tiny = Tiny::load(&mut m)?;
    let one = BigUint::from(1u8);
    let counts = count::orbit_counts(
        &mut m,
        &bits(9),
        &Tiny::roles(),
        &tiny.guards(),
        &tiny.reached,
        true,
        &one,
    )?;
    assert_eq!(
        (counts.distinct, counts.generated),
        (7u8.into(), 19u8.into())
    );

    // Each exported set is the conjunction this crate builds for the
    // permutation at the same position of `itertools.permutations`.
    let roles = Tiny::roles();
    let orders = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for (order, equations) in orders.iter().zip(&tiny.replay.count.permutations) {
        let mut fixed = m.constant(true);
        for (t, &u) in order.iter().enumerate() {
            for (&x, &y) in roles[t].iter().zip(&roles[u]) {
                let (x, y) = (m.current(x)?, m.current(y)?);
                let equal = m.equiv(&x, &y)?;
                fixed = m.and(&fixed, &equal)?;
            }
        }
        let exported: Vec<&Bdd> = equations.iter().map(|e| &tiny.diagrams[e]).collect();
        assert_eq!(m.conjunction(exported)?, fixed, "{order:?}");
    }

    // Without symmetry every labeled state counts.
    let labeled = count::orbit_counts(
        &mut m,
        &bits(9),
        &roles,
        &tiny.guards(),
        &tiny.reached,
        false,
        &one,
    )?;
    assert_eq!(
        labeled.distinct,
        count::states(&m, &tiny.reached, &bits(9))?
    );
    assert!(labeled.distinct > BigUint::from(7u8));

    // One state of an orbit of three: the sums are not multiples of six.
    let point: Vec<(Bit, bool)> = (0..9).map(|bit| (Bit(bit), bit == 0)).collect();
    let lopsided = m.cube(&point)?;
    let error = count::orbit_counts(&mut m, &bits(9), &roles, &[], &lopsided, true, &one);
    assert_eq!(
        error,
        Err(Error::Bug("incomplete symmetry orbit".to_owned()))
    );
    Ok(())
}

/// A document to hang a model on: the counts read the model's bits, roles
/// and action guards, not its specification.
fn document() -> SymbolicInput {
    let analysis = dive_sema::analyze_source(
        "Flag.tla",
        "---- MODULE Flag ----\n\
         VARIABLE on\n\
         Init == on = FALSE\n\
         Next == on' = ~on\n\
         ====\n",
        &dive_sema::Options::default(),
    );
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lowering"));
    let body = |name: &str| ir.def(ir.root_def(name).expect("a definition")).body;
    SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body("Init"),
        invariants: Vec::new(),
        next: body("Next"),
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: None,
        ir,
    }
}

/// The engine's entry points read the same numbers off a model: the Base
/// body of the `counts` hook, `state_count` and `content_identity`.
#[test]
fn a_model_counts_through_the_dialect_hook() -> Result<(), Error> {
    let mut m = Manager::new(&Limits::default())?;
    let tiny = Tiny::load(&mut m)?;
    let doc = document();
    let mut model = Model::new(doc.clone(), &m);
    model.width = 9;
    model.roles = Tiny::roles();
    model.action_effects = tiny
        .guards()
        .into_iter()
        .map(|guard| (guard.clone(), Rc::from(Vec::new())))
        .collect();
    let limits = Limits::default();
    let mut cx = Cx::new(&doc.ir, &mut m, &mut model, &Base, &limits);

    let one = BigUint::from(1u8);
    let counts = dialect::counts(&mut cx, &tiny.reached, true, &one)?;
    assert_eq!(
        (counts.distinct, counts.generated),
        (7u8.into(), 19u8.into())
    );
    let labeled = dialect::counts(&mut cx, &tiny.reached, false, &one)?;
    assert_eq!(
        labeled.distinct,
        count::state_count(&mut cx, &tiny.reached)?
    );
    assert_eq!(
        count::content_identity(&mut cx, &tiny.reached)?,
        Identities::receipt().hex(cx.manager, &tiny.reached)?
    );
    Ok(())
}

/// A care bit the manager never declared is a bug in the caller, for a pick
/// as for every other operation: no state is invented for it.
#[test]
fn picks_reject_an_undeclared_care_bit() -> Result<(), Error> {
    let mut m = Manager::with_bits(["x", "y"], &Limits::default())?;
    let (x, y) = (m.current(Bit(0))?, m.current(Bit(1))?);
    let f = m.xor(&x, &y)?;
    let unknown = |var: u32| Error::Bug(format!("unknown BDD variable {var}"));
    assert_eq!(m.current(Bit(2)), Err(unknown(4)));
    for stranger in [Bit(2), Bit(PAIRS), Bit(u32::MAX)] {
        let care = [Bit(0), stranger, Bit(1)];
        let expected = unknown(stranger.current().index());
        assert_eq!(m.pick(&f, &care), Err(expected.clone()));
        assert_eq!(m.pick(&m.constant(false), &care), Err(expected.clone()));
        assert_eq!(m.pick_iter(&f, &care).err(), Some(expected.clone()));
        assert_eq!(m.sat_count(&f, &care), Err(expected));
    }
    assert_eq!(m.pick(&f, &[Bit(1), Bit(0)])?, Some(vec![true, false]));
    let states: Vec<Vec<bool>> = m
        .pick_iter(&f, &[Bit(1), Bit(0)])?
        .collect::<Result<_, _>>()?;
    assert_eq!(states, [[true, false], [false, true]]);
    Ok(())
}

/// A function that needs many nodes under any order: the middle bit of a
/// product.
fn hard(m: &mut Manager, width: u32) -> Result<Bdd, Error> {
    let xs: Vec<Bdd> = (0..width)
        .map(|i| m.current(Bit(i)))
        .collect::<Result<_, _>>()?;
    let ys: Vec<Bdd> = (width..2 * width)
        .map(|i| m.current(Bit(i)))
        .collect::<Result<_, _>>()?;
    let mut sum: Vec<Bdd> = vec![m.constant(false); 2 * width as usize];
    for (shift, y) in ys.iter().enumerate() {
        let mut carry = m.constant(false);
        for (position, x) in xs.iter().enumerate() {
            let term = m.and(x, y)?;
            let at = shift + position;
            let partial = m.xor(&sum[at], &term)?;
            let both = m.and(&sum[at], &term)?;
            let through = m.and(&partial, &carry)?;
            sum[at] = m.xor(&partial, &carry)?;
            carry = m.or(&both, &through)?;
        }
        sum[shift + xs.len()] = carry;
    }
    Ok(sum[width as usize].clone())
}

/// A node budget and a cancellation are stops, whatever was running, and
/// the manager still answers afterwards.
#[test]
fn budgets_and_cancellation_stop_the_run() -> Result<(), Error> {
    let mut roomy = Manager::new(&Limits::default())?;
    let f = hard(&mut roomy, 8)?;
    assert!(roomy.dag_size(&f)? > 512);

    let mut tight = Manager::new(&Limits::default().with_node_budget(512))?;
    assert_eq!(
        hard(&mut tight, 8),
        Err(Error::Stopped(StopReason::NodeBudget { budget: 512 }))
    );
    let x = tight.current(Bit(0))?;
    assert_eq!(count::states(&tight, &x, &bits(2))?, 2u8.into());

    // The hook fires after a number of polls: construction passes, and the
    // count loop or the diagram operation under it stops.
    let polls = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&polls);
    let limits = Limits::default().with_cancel(Arc::new(move || seen.load(Ordering::Relaxed) > 0));
    let mut m = Manager::new(&limits)?;
    let f = hard(&mut m, 6)?;
    let roles = vec![vec![Bit(0)], vec![Bit(1)], vec![Bit(2)]];
    let one = BigUint::from(1u8);
    let before = count::orbit_counts(&mut m, &bits(12), &roles, &[&f], &f, false, &one)?;
    assert!(before.distinct > BigUint::default());
    polls.store(1, Ordering::Relaxed);
    assert_eq!(
        count::orbit_counts(&mut m, &bits(12), &roles, &[&f], &f, false, &one),
        Err(Error::Stopped(StopReason::Canceled))
    );
    assert_eq!(m.check(), Err(Error::Stopped(StopReason::Canceled)));
    let mut sums = Burnside::default();
    assert_eq!(
        sums.add(&mut m, &bits(12), &f, &[&f]),
        Err(Error::Stopped(StopReason::Canceled))
    );
    assert_eq!(
        m.domain(std::slice::from_ref(&f), 1),
        Err(Error::Stopped(StopReason::Canceled))
    );
    polls.store(0, Ordering::Relaxed);
    assert_eq!(
        count::orbit_counts(&mut m, &bits(12), &roles, &[&f], &f, false, &one)?,
        before
    );
    Ok(())
}

/// One bind and search of `ReplayTiny` with its counts and identity.
fn tiny_session(m: &mut Manager) -> Result<(usize, String), Error> {
    let tiny = Tiny::load(m)?;
    let one = BigUint::from(1u8);
    let counts = count::orbit_counts(
        m,
        &bits(9),
        &Tiny::roles(),
        &tiny.guards(),
        &tiny.reached,
        true,
        &one,
    )?;
    assert_eq!(
        (counts.distinct, counts.generated),
        (7u8.into(), 19u8.into())
    );
    let identity = Identities::receipt().hex(m, &tiny.reached)?;
    Ok((m.stats().peak_nodes, identity))
}

fn best_of(runs: usize, mut body: impl FnMut() -> Result<(), Error>) -> Result<Duration, Error> {
    let mut best = Duration::MAX;
    for _ in 0..runs {
        let started = Instant::now();
        body()?;
        best = best.min(started.elapsed());
    }
    Ok(best)
}

/// A session declares 2048 bit pairs whatever the model needs. On a 9-bit
/// model that costs no node and no time worth naming: the same diagrams,
/// the same peak, and a whole session well inside a generous bound next to
/// a manager that declares the nine pairs alone.
#[test]
fn declared_pairs_cost_nothing_on_a_small_model() -> Result<(), Error> {
    let limits = Limits::default();
    let mut full = Manager::new(&limits)?;
    assert_eq!(full.pairs(), 2048);
    assert_eq!(full.stats().nodes, 0);
    let mut nine = Manager::with_bits((0..9).map(|bit| format!("b{bit}")), &limits)?;
    assert_eq!(tiny_session(&mut full)?, tiny_session(&mut nine)?);

    let small = best_of(20, || {
        let names = (0..9).map(|bit| format!("b{bit}"));
        tiny_session(&mut Manager::with_bits(names, &limits)?).map(drop)
    })?;
    let wide = best_of(20, || tiny_session(&mut Manager::new(&limits)?).map(drop))?;
    assert!(
        wide < small * 4 + Duration::from_millis(50),
        "2048 declared pairs: {wide:?}; nine: {small:?}"
    );
    Ok(())
}

/// A random function over six bits, as a truth table.
fn table_function(m: &mut Manager, table: u64, order: &[u32]) -> Result<Bdd, Error> {
    let mut f = m.constant(false);
    for row in order {
        if table >> row & 1 == 1 {
            let point: Vec<(Bit, bool)> =
                (0..6).map(|bit| (Bit(bit), row >> bit & 1 == 1)).collect();
            let cube = m.cube(&point)?;
            f = m.or(&f, &cube)?;
        }
    }
    Ok(f)
}

proptest! {
    /// A count is the number of true rows times the free bits, and an
    /// identity is the function's alone: a different construction order or
    /// another manager gives the same bytes.
    #[test]
    fn counts_and_identities_are_the_functions_own(table: u64, free in 0u32..200) {
        let limits = Limits::default();
        let mut m = Manager::new(&limits).expect("a manager");
        let forward: Vec<u32> = (0..64).collect();
        let backward: Vec<u32> = (0..64).rev().collect();
        let f = table_function(&mut m, table, &forward).expect("a function");
        let rows = BigUint::from(table.count_ones());
        prop_assert_eq!(count::states(&m, &f, &bits(6 + free)).expect("a count"), rows << free);

        let mut other = Manager::new(&limits).expect("a manager");
        let noise = hard(&mut other, 4).expect("noise");
        let g = table_function(&mut other, table, &backward).expect("a function");
        drop(noise);
        for mut identities in [Identities::receipt(), Identities::cache()] {
            let ours = identities.digest(&mut m, &f).expect("an identity");
            identities.clear();
            prop_assert_eq!(ours, identities.digest(&mut other, &g).expect("an identity"));
        }
        let negated = m.not(&f).expect("a complement");
        prop_assert_ne!(
            Identities::receipt().digest(&mut m, &f).expect("an identity"),
            Identities::receipt().digest(&mut m, &negated).expect("an identity")
        );
    }
}

#[test]
fn fixed_sets_keep_asymmetric_guards_on_interleaved_lanes() -> Result<(), Error> {
    let mut manager = Manager::new(&Limits::default())?;
    let roles =
        [[0, 9], [3, 12], [1, 8], [4, 11], [2, 7], [5, 10]].map(|[a, b]| vec![Bit(a), Bit(b)]);
    let all = manager.constant(true);
    let first = manager.current(Bit(0))?;
    let second = manager.current(Bit(3))?;
    let pair = manager.and(&first, &second)?;
    let mut counts = |guards: &[&Bdd]| {
        count::orbit_counts(
            &mut manager,
            &bits(13),
            &roles,
            guards,
            &all,
            true,
            &big("17"),
        )
    };
    // Two choices for the unpermuted bit and C(9,6) multisets of lane
    // values. With k of the six flags set, k*(k-1) ordered pairs enable the guard.
    // A single guard gives a non-integral average. Five copies sum to
    // 2 * sum((k+1)*(7-k)*k*(k-1)/6, k=0..6) = 252 emissions.
    assert!(
        matches!(counts(&[&pair]), Err(Error::Bug(message)) if message == "incomplete symmetry orbit")
    );
    let result = counts(&[&pair; 5])?;
    assert_eq!(result.distinct, big("168"));
    assert_eq!(result.generated, big("269"));
    Ok(())
}
