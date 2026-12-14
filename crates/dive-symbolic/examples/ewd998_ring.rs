//! Exact source-pinned EWD998 benchmark with finite binary decision diagrams.
//!
//! A hand translation of `specifications/ewd998/EWD998.tla` of the pinned
//! Examples checkout: the token ring that detects termination, with typed
//! counters and the configured state constraint. It closes the reachable
//! states, checks the three invariants on them and on the generated states
//! the constraint excludes, and checks the two temporal properties by a
//! ranking argument on terminated states. Ported from
//! `scripts/perf/scale/ewd998.py`; it prints the same row.
//!
//! ```sh
//! cargo run --release -p dive-symbolic --example ewd998_ring -- \
//!     EWD998_DIRECTORY --modules COMMUNITY_MODULES_DIRECTORY --nodes 4 --image-threads 4
//! cargo run --release -p dive-symbolic --example ewd998_ring -- --directed-probe
//! cargo run --release -p dive-symbolic --example ewd998_ring -- --graph ewd2.dot
//! ```
//!
//! The first form checks the digests of the sources and prints the row of
//! the ring. `--directed-probe` follows the five-node token path that leaves
//! the graph constraint (`test_ewd998_probe.py`). `--graph` compares initial
//! states and successors with a complete two-node TLC graph, written by TLC
//! with `-dump dot,actionlabels` (`ewd998_graph.py`).

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use dive_bdd::{BddManager, ImageAction, ImagePart, Var};
use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::pyjson::{self, Json, Style};
use dive_symbolic::{Error, Limits, Row, count, fixture};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};

/// The admitted sources in the model directory, with their SHA-256.
const SOURCES: [(&str, &str); 4] = [
    (
        "EWD998.cfg",
        "4e47f078297118a6e31953eddf6a8a6d469d32464ec1d22b902c041c587e5d59",
    ),
    (
        "EWD998.tla",
        "b51ba3587e0d1b88a38cc15cd667b7a50ccb72e7f5f79f7260c97e473f9392e8",
    ),
    (
        "AsyncTerminationDetection.tla",
        "c1b15be68a73c6e5f69c5c09f2736870182a9b0765ad9860452240119911b030",
    ),
    (
        "Folds.tla",
        "2f8c0a7de9a64a5276a78cb7b048e18038d37787439bb9e60df126dc7608a35a",
    ),
];

/// The SHA-256 of the `Functions` module the model binds.
const FUNCTIONS: &str = "b54ff63b7c76c327525c17c188d5f9f5e53d92f3fd701f5e2ba54f0f54391063";

/// Standard modules, and the trace modules pinned TLC also loads, that
/// neither directory may shadow.
const STANDARD: [&str; 7] = [
    "Naturals",
    "Integers",
    "FiniteSets",
    "Sequences",
    "_TLCTrace",
    "TLC",
    "TLCExt",
];

const USAGE: &str =
    "usage: ewd998_ring SOURCE --modules DIRECTORY [--nodes {2,3,4,5}] [--image-threads N]
                    [--replay-fixture [--skip-engine-check]]
       ewd998_ring --directed-probe [--image-threads N]
       ewd998_ring --graph DOT [--image-threads N]";

/// Why a run did not print its row.
#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    /// The command line is not one of the three forms.
    Usage(String),
    /// A source is missing or differs, or a property does not hold. The
    /// text is the message of the Python original.
    Check(String),
    /// The engine stopped or found a bug in itself.
    Engine(Error),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(text) | Self::Check(text) => f.write_str(text),
            Self::Engine(error) => error.fmt(f),
        }
    }
}

impl From<Error> for Failure {
    fn from(error: Error) -> Self {
        Self::Engine(error)
    }
}

impl From<dive_bdd::BddError> for Failure {
    fn from(error: dive_bdd::BddError) -> Self {
        Self::Engine(error.into())
    }
}

/// Whether `left` and `right` share a state.
fn meet(m: &mut Manager, left: &Bdd, right: &Bdd) -> Result<bool, Error> {
    let both = m.and(left, right)?;
    Ok(!m.is_false(&both))
}

fn failed<T>(text: impl Into<String>) -> Result<T, Failure> {
    Err(Failure::Check(text.into()))
}

fn sha256(path: &Path) -> Result<String, Failure> {
    let bytes = std::fs::read(path)
        .map_err(|error| Failure::Check(format!("{}: {error}", path.display())))?;
    let mut text = String::with_capacity(64);
    for byte in Sha256::digest(&bytes) {
        // Writing to a String cannot fail.
        let _ = write!(text, "{byte:02x}");
    }
    Ok(text)
}

/// Checks that `source` holds the admitted model and that `modules`, the
/// pinned `CommunityModules` directory, supplies the `Functions` module it
/// binds, with no standard module shadowed.
///
/// # Errors
///
/// [`Failure::Check`] naming the file that is missing, differs or shadows.
pub fn admit(source: &Path, modules: &Path) -> Result<(), Failure> {
    for (name, expected) in SOURCES {
        if sha256(&source.join(name))? != expected {
            return failed(format!("source differs from the admitted model: {name}"));
        }
    }
    let local = source.join("Functions.tla");
    let resolved = if local.exists() {
        local
    } else {
        modules.join("Functions.tla")
    };
    if sha256(&resolved)? != FUNCTIONS {
        return failed("the bound Functions module differs");
    }
    for directory in [source, modules] {
        for name in STANDARD {
            if directory.join(format!("{name}.tla")).exists() {
                return failed(format!("shadowed standard module: {name}"));
            }
        }
    }
    Ok(())
}

/// The values a field may take, each with the states in which it takes it.
type Terms = BTreeMap<i64, Bdd>;

const POS: usize = 0;
const BLACK: usize = 1;
const Q: usize = 2;

/// The fields of the ring and their binary layout. A field is a position
/// in `bounds` and `bits`: the token's position, color and count, then
/// every node's color, activity, counter and pending messages.
struct Keys {
    n: usize,
    bounds: Vec<(i64, i64)>,
    bits: Vec<Vec<Bit>>,
    color: Vec<usize>,
    active: Vec<usize>,
    counter: Vec<usize>,
    pending: Vec<usize>,
}

impl Keys {
    /// The layout of `n` nodes and the bit names in declaration order.
    fn new(n: usize, probe_ceiling: Option<i64>) -> Result<(Self, Vec<String>), Failure> {
        let last = i64::try_from(n)
            .ok()
            .and_then(|nodes| nodes.checked_sub(1))
            .filter(|last| (1..=1024).contains(last))
            .ok_or_else(|| Failure::Check("a ring has at least two nodes".to_owned()))?;
        let ceiling = probe_ceiling.unwrap_or_else(|| (3 * last).min(9));
        let mut names = vec!["pos".to_owned(), "black".to_owned(), "q".to_owned()];
        let mut bounds = vec![(0, last), (0, 1), (-3 * last * last, ceiling)];
        let mut vector = |prefix: &str, lo: i64, hi: i64| -> Vec<usize> {
            let start = names.len();
            for node in 0..n {
                names.push(format!("{prefix}{node}"));
                bounds.push((lo, hi));
            }
            (start..start + n).collect()
        };
        let color = vector("color", 0, 1);
        let active = vector("active", 0, 1);
        let counter = vector("counter", -3 * last, 3);
        let pending = vector("pending", 0, 3);
        let mut bits = Vec::with_capacity(names.len());
        let mut bit_names = Vec::new();
        for (name, &(lo, hi)) in names.iter().zip(&bounds) {
            let width = (hi - lo).cast_unsigned().bit_width().max(1);
            let mut field = Vec::new();
            for position in 0..width {
                let bit = u32::try_from(bit_names.len())
                    .map_err(|_| Failure::Check("too many state bits".to_owned()))?;
                field.push(Bit(bit));
                bit_names.push(format!("{name}_{position}"));
            }
            bits.push(field);
        }
        let keys = Self {
            n,
            bounds,
            bits,
            color,
            active,
            counter,
            pending,
        };
        Ok((keys, bit_names))
    }
}

/// The states in which `key` is `value`, in the current state or, with
/// `successor`, in the next one. False outside the field's bounds.
fn literal(
    m: &mut Manager,
    keys: &Keys,
    key: usize,
    value: i64,
    successor: bool,
) -> Result<Bdd, Error> {
    let (lo, hi) = keys.bounds[key];
    let Some(offset) = (lo <= value && value <= hi)
        .then(|| u64::try_from(value - lo).ok())
        .flatten()
    else {
        return Ok(m.constant(false));
    };
    let mut bits = Vec::with_capacity(keys.bits[key].len());
    for &bit in &keys.bits[key] {
        bits.push(if successor {
            m.next(bit)?
        } else {
            m.current(bit)?
        });
    }
    m.encoding(&bits, offset)
}

/// The relation that gives `key` each value of `terms` under its condition.
fn assignment_of(m: &mut Manager, keys: &Keys, key: usize, terms: &Terms) -> Result<Bdd, Error> {
    let mut relation = m.constant(false);
    for (&value, condition) in terms {
        let target = literal(m, keys, key, value, true)?;
        let term = m.and(condition, &target)?;
        relation = m.or(&relation, &term)?;
    }
    Ok(relation)
}

/// The one value `value`, unconditionally.
fn constant(m: &Manager, value: i64) -> Terms {
    Terms::from([(value, m.constant(true))])
}

/// The values of `terms` moved by `delta`.
fn shift(terms: &Terms, delta: i64) -> Terms {
    terms
        .iter()
        .map(|(value, clause)| (value + delta, clause.clone()))
        .collect()
}

/// The states in which `key` is `value` under `observations`.
fn matching(m: &Manager, observations: &[&Terms], key: usize, value: i64) -> Bdd {
    observations[key]
        .get(&value)
        .cloned()
        .unwrap_or_else(|| m.constant(false))
}

/// The sum of the fields `which`, each value with its states.
fn sum_of(m: &mut Manager, which: &[usize], observations: &[&Terms]) -> Result<Terms, Error> {
    let mut totals = constant(m, 0);
    for &key in which {
        let mut new = Terms::new();
        for (total, prior) in &totals {
            for (value, clause) in observations[key] {
                let both = m.and(prior, clause)?;
                let slot = new
                    .entry(total + value)
                    .or_insert_with(|| m.constant(false));
                *slot = m.or(slot, &both)?;
            }
        }
        totals = new;
    }
    Ok(totals)
}

/// The states in which a value of `left` and one of `right` satisfy
/// `predicate`.
fn compare(
    m: &mut Manager,
    left: &Terms,
    right: &Terms,
    predicate: impl Fn(i64, i64) -> bool,
) -> Result<Bdd, Error> {
    let mut result = m.constant(false);
    for (&i, x) in left {
        for (&j, y) in right {
            if predicate(i, j) {
                let both = m.and(x, y)?;
                result = m.or(&result, &both)?;
            }
        }
    }
    Ok(result)
}

/// The states in which some value of `terms` satisfies `keep`.
fn where_value(m: &mut Manager, terms: &Terms, keep: impl Fn(i64) -> bool) -> Result<Bdd, Error> {
    m.any(
        terms
            .iter()
            .filter(|&(&value, _)| keep(value))
            .map(|(_, clause)| clause),
    )
}

/// `terminated` and `terminationDetected` of the abstract specification.
fn termination_predicates(
    m: &mut Manager,
    keys: &Keys,
    observations: &[&Terms],
) -> Result<(Bdd, Bdd), Error> {
    let mut terminated = m.constant(true);
    for &key in keys.active.iter().chain(&keys.pending) {
        terminated = m.and(&terminated, &matching(m, observations, key, 0))?;
    }
    let mut detected = m.constant(true);
    for key in [POS, BLACK, keys.color[0], keys.active[0]] {
        detected = m.and(&detected, &matching(m, observations, key, 0))?;
    }
    let total = sum_of(m, &[Q, keys.counter[0]], observations)?;
    let zero = total.get(&0).cloned().unwrap_or_else(|| m.constant(false));
    detected = m.and(&detected, &zero)?;
    Ok((terminated, detected))
}

/// `TypeOK`, `Inv` and the detection invariant over `observations`.
fn invariant(m: &mut Manager, keys: &Keys, observations: &[&Terms]) -> Result<Bdd, Error> {
    let totals = sum_of(m, &keys.counter, observations)?;
    let messages = sum_of(m, &keys.pending, observations)?;
    let equal_total = compare(m, &totals, &messages, |i, j| i == j)?;
    let (terminated, detected) = termination_predicates(m, keys, observations)?;
    let mut clauses = Vec::new();
    for &key in &keys.pending {
        clauses.push(where_value(m, observations[key], |value| value >= 0)?);
    }
    for i in 0..keys.n {
        let mut passive = m.constant(true);
        for &key in &keys.active[i + 1..] {
            passive = m.and(&passive, &matching(m, observations, key, 0))?;
        }
        let later = sum_of(m, &keys.counter[i + 1..], observations)?;
        let counted = compare(m, observations[Q], &later, |i, j| i == j)?;
        let mut upto = vec![Q];
        upto.extend_from_slice(&keys.counter[..=i]);
        let sum = sum_of(m, &upto, observations)?;
        let positive = where_value(m, &sum, |value| value > 0)?;
        let mut black = matching(m, observations, BLACK, 1);
        for &key in &keys.color[..=i] {
            black = m.or(&black, &matching(m, observations, key, 1))?;
        }
        let here = matching(m, observations, POS, i64::try_from(i).unwrap_or(i64::MAX));
        let mut clause = m.not(&here)?;
        let settled = m.and(&passive, &counted)?;
        for term in [&settled, &positive, &black] {
            clause = m.or(&clause, term)?;
        }
        clauses.push(clause);
    }
    let all = m.conjunction(&clauses)?;
    let sound = m.not(&detected)?;
    let sound = m.or(&sound, &terminated)?;
    let result = m.and(&equal_total, &all)?;
    m.and(&result, &sound)
}

/// `values` with the fields `updates` assigns replaced by their new terms.
fn overlay<'a>(values: &'a [Terms], updates: &'a [(usize, Terms)]) -> Vec<&'a Terms> {
    let mut observations: Vec<&Terms> = values.iter().collect();
    for (key, terms) in updates {
        observations[*key] = terms;
    }
    observations
}

/// The states in which an update gives a field a value outside its bounds.
fn escaped(m: &mut Manager, values: &[Terms], updates: &[(usize, Terms)]) -> Result<Bdd, Error> {
    let mut result = m.constant(false);
    for (key, terms) in updates {
        for (value, condition) in terms {
            if !values[*key].contains_key(value) {
                result = m.or(&result, condition)?;
            }
        }
    }
    Ok(result)
}

/// One disjunct of the next-state relation.
struct Action {
    name: &'static str,
    witness: Bdd,
    relation: Bdd,
    changed: Vec<Bit>,
    updates: Vec<(usize, Terms)>,
}

impl Action {
    fn new(
        m: &mut Manager,
        keys: &Keys,
        name: &'static str,
        witness: Bdd,
        updates: Vec<(usize, Terms)>,
    ) -> Result<Self, Error> {
        let mut relation = m.constant(true);
        for (key, terms) in &updates {
            let assignment = assignment_of(m, keys, *key, terms)?;
            relation = m.and(&relation, &assignment)?;
        }
        let relation = m.and(&witness, &relation)?;
        let changed = updates
            .iter()
            .flat_map(|(key, _)| keys.bits[*key].iter().copied())
            .collect();
        Ok(Self {
            name,
            witness,
            relation,
            changed,
            updates,
        })
    }

    fn is_system(&self) -> bool {
        matches!(self.name, "initiate" | "pass")
    }

    /// The action as one image step.
    fn step(&self, m: &Manager) -> ImageAction<Bdd> {
        ImageAction {
            guard: m.constant(true),
            parts: vec![ImagePart {
                relation: self.relation.clone(),
                quantify: self.changed.iter().map(|bit| bit.current()).collect(),
                rename: self
                    .changed
                    .iter()
                    .map(|bit| (bit.next(), bit.current()))
                    .collect(),
            }],
        }
    }
}

/// The actions of the ring, in the order of the Python original.
fn transitions(m: &mut Manager, keys: &Keys, values: &[Terms]) -> Result<Vec<Action>, Error> {
    let observations: Vec<&Terms> = values.iter().collect();
    let is = |m: &Manager, key: usize, value: i64| matching(m, &observations, key, value);
    let mut actions = Vec::new();
    // The three satisfied alternatives each generate a TLC witness, even
    // when they take the very same initial-probe transition.
    let surplus = sum_of(m, &[keys.counter[0], Q], &observations)?;
    let initiates = [
        is(m, BLACK, 1),
        is(m, keys.color[0], 1),
        where_value(m, &surplus, |value| value > 0)?,
    ];
    let last = keys.bounds[POS].1;
    for clause in &initiates {
        let witness = m.and(&is(m, POS, 0), clause)?;
        let updates = vec![
            (POS, constant(m, last)),
            (Q, constant(m, 0)),
            (BLACK, constant(m, 0)),
            (keys.color[0], constant(m, 0)),
        ];
        actions.push(Action::new(m, keys, "initiate", witness, updates)?);
    }
    for (i, at) in (0..keys.n).zip(0_i64..) {
        let (active, color) = (keys.active[i], keys.color[i]);
        let (counter, pending) = (keys.counter[i], keys.pending[i]);
        if i > 0 {
            let black = m.or(&is(m, BLACK, 1), &is(m, color, 1))?;
            let white = m.not(&black)?;
            let witness = m.and(&is(m, POS, at), &is(m, active, 0))?;
            let updates = vec![
                (POS, constant(m, at - 1)),
                (Q, sum_of(m, &[Q, counter], &observations)?),
                (BLACK, Terms::from([(0, white), (1, black)])),
                (color, constant(m, 0)),
            ];
            actions.push(Action::new(m, keys, "pass", witness, updates)?);
        }
        for j in 0..keys.n {
            if i != j {
                let receiver = keys.pending[j];
                let updates = vec![
                    (counter, shift(&values[counter], 1)),
                    (receiver, shift(&values[receiver], 1)),
                ];
                actions.push(Action::new(m, keys, "send", is(m, active, 1), updates)?);
            }
        }
        let witness = m.not(&is(m, pending, 0))?;
        let updates = vec![
            (counter, shift(&values[counter], -1)),
            (pending, shift(&values[pending], -1)),
            (active, constant(m, 1)),
            (color, constant(m, 1)),
        ];
        actions.push(Action::new(m, keys, "receive", witness, updates)?);
        let updates = vec![(active, constant(m, 0))];
        actions.push(Action::new(
            m,
            keys,
            "deactivate",
            is(m, active, 1),
            updates,
        )?);
    }
    Ok(actions)
}

/// The finite relation of an `n`-node ring.
pub struct Ring {
    m: Manager,
    keys: Keys,
    threads: usize,
    variables: Vec<Bit>,
    values: Vec<Terms>,
    initial: Bdd,
    terminated: Bdd,
    detected: Bdd,
    actions: Vec<Action>,
    steps: Vec<ImageAction<Bdd>>,
}

impl Ring {
    /// The ring of `n` nodes. Images run on up to `threads` threads; the
    /// row is the same for every thread count.
    ///
    /// # Errors
    ///
    /// [`Failure::Check`] for fewer than two nodes, or an engine stop.
    pub fn new(n: usize, threads: usize) -> Result<Self, Failure> {
        Self::with_ceiling(n, None, threads)
    }

    /// The ring whose token count may reach `probe_ceiling` instead of the
    /// configured constraint.
    fn with_ceiling(n: usize, probe_ceiling: Option<i64>, threads: usize) -> Result<Self, Failure> {
        let (keys, names) = Keys::new(n, probe_ceiling)?;
        let limits = Limits::default().with_memory_estimate(1 << 30);
        let mut m = Manager::with_bits(names, &limits)?;
        let mut values = Vec::with_capacity(keys.bounds.len());
        for (key, &(lo, hi)) in keys.bounds.iter().enumerate() {
            let mut terms = Terms::new();
            for value in lo..=hi {
                terms.insert(value, literal(&mut m, &keys, key, value, false)?);
            }
            values.push(terms);
        }
        let observations: Vec<&Terms> = values.iter().collect();
        let mut initial = m.constant(true);
        for terms in &values {
            let valid = m.any(terms.values())?;
            initial = m.and(&initial, &valid)?;
        }
        initial = m.and(&initial, &matching(&m, &observations, Q, 0))?;
        initial = m.and(&initial, &matching(&m, &observations, BLACK, 1))?;
        for &key in keys.counter.iter().chain(&keys.pending) {
            initial = m.and(&initial, &matching(&m, &observations, key, 0))?;
        }
        let (terminated, detected) = termination_predicates(&mut m, &keys, &observations)?;
        let actions = transitions(&mut m, &keys, &values)?;
        let steps = actions.iter().map(|action| action.step(&m)).collect();
        let variables = keys.bits.iter().flatten().copied().collect();
        Ok(Self {
            m,
            keys,
            threads,
            variables,
            values,
            initial,
            terminated,
            detected,
            actions,
            steps,
        })
    }

    /// The number of current-state assignments in `root`.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] if `root` reads a next-state bit.
    pub fn state_count(&self, root: &Bdd) -> Result<BigUint, Error> {
        count::states(&self.m, root, &self.variables)
    }

    /// Whether `f` holds somewhere.
    fn some(&self, f: &Bdd) -> bool {
        !self.m.is_false(f)
    }

    /// `left & ~right`.
    fn without(&mut self, left: &Bdd, right: &Bdd) -> Result<Bdd, Error> {
        let outside = self.m.not(right)?;
        self.m.and(left, &outside)
    }

    /// The successors of `states` under every action.
    fn successors(&mut self, states: &Bdd) -> Result<Bdd, Error> {
        self.m.image(states, &self.steps, self.threads)
    }

    /// The predecessors of `states` under action `index`.
    fn preimage(&mut self, states: &Bdd, index: usize) -> Result<Bdd, Error> {
        let action = &self.actions[index];
        let next_states = self.m.prime(states, &action.changed)?;
        let next: Vec<Var> = action.changed.iter().map(|bit| bit.next()).collect();
        self.m.and_exists(&next_states, &action.relation, &next)
    }

    /// The single state with these field values, in the order of
    /// [`Keys`]: false if a value is outside its field.
    fn state(&mut self, values: &BTreeMap<usize, i64>) -> Result<Bdd, Failure> {
        if values.len() != self.values.len() {
            return failed("a state binds every field once");
        }
        let mut cube = self.m.constant(true);
        for (&key, value) in values {
            let observations: Vec<&Terms> = self.values.iter().collect();
            let term = matching(&self.m, &observations, key, *value);
            cube = self.m.and(&cube, &term)?;
        }
        Ok(cube)
    }

    /// Closes the reachable states and checks every property.
    ///
    /// # Errors
    ///
    /// [`Failure::Check`] naming the property that does not hold, or an
    /// engine stop.
    pub fn check(&mut self) -> Result<Json, Failure> {
        let mut frontier = self.initial.clone();
        let mut reached = self.initial.clone();
        let mut depth = 1_u64;
        loop {
            let source = if self.m.dag_size(&frontier)? <= self.m.dag_size(&reached)? {
                &frontier
            } else {
                &reached
            };
            let image = self.m.image(source, &self.steps, self.threads)?;
            let new = self.without(&image, &reached)?;
            if !self.some(&new) {
                break;
            }
            reached = self.m.or(&reached, &new)?;
            frontier = new;
            depth += 1;
        }
        let observations: Vec<&Terms> = self.values.iter().collect();
        let holds = invariant(&mut self.m, &self.keys, &observations)?;
        let broken = self.without(&reached, &holds)?;
        if self.some(&broken) {
            return failed("state invariant");
        }
        let initial = self.state_count(&self.initial)?;
        let mut generated = initial.clone();
        for index in 0..self.actions.len() {
            let enabled = self.m.and(&reached, &self.actions[index].witness)?;
            generated += self.state_count(&enabled)?;
        }
        let excluded = self.boundary(&reached)?;
        let final_nodes = self.m.dag_size(&reached)?;
        let distinct = self.state_count(&reached)?;
        let temporal = self.temporal(&reached)?;
        Ok(Json::object([
            ("nodes", Json::from(self.keys.n)),
            ("initial", Json::from(initial)),
            ("distinct", Json::from(distinct)),
            ("generated", Json::from(generated)),
            ("depth", Json::from(depth)),
            ("left_on_queue", Json::from(0_u64)),
            ("constraint_excluded_witnesses", Json::from(excluded)),
            ("final_bdd_nodes", Json::from(final_nodes)),
            ("terminated", Json::from(temporal.terminated)),
            ("detected", Json::from(temporal.detected)),
            ("max_system_steps", Json::from(temporal.rank)),
            (
                "progress_paths_leaving_constraint",
                Json::from(temporal.unranked),
            ),
        ]))
    }

    fn replay_body(&mut self) -> Result<Json, Error> {
        let observations: Vec<&Terms> = self.values.iter().collect();
        let holds = invariant(&mut self.m, &self.keys, &observations)?;
        let problem = fixture::Problem {
            variables: self.variables.clone(),
            initial: self.initial.clone(),
            constraint: self.m.constant(true),
            initial_generated: self.state_count(&self.initial)?,
            actions: self
                .actions
                .iter()
                .zip(&self.steps)
                .map(|(action, steps)| fixture::Action {
                    guard: steps.guard.clone(),
                    count_guard: action.witness.clone(),
                    partitions: steps.parts.clone().into(),
                })
                .collect(),
            checks: vec![fixture::Check {
                name: "invariant".to_owned(),
                kind: "invariant",
                final_only: true,
                holds,
            }],
            count: vec![Vec::new()],
        };
        fixture::encode(&mut self.m, &problem)
    }

    /// The generated occurrences the state constraint keeps off the queue,
    /// after checking the invariant on their destinations.
    fn boundary(&mut self, reached: &Bdd) -> Result<BigUint, Failure> {
        // TLC checks state invariants even on generated destinations that its
        // state constraint excludes from the queue. Keep mathematical outputs
        // of every assignment before clipping to the finite search encoding.
        let mut occurrences = BigUint::default();
        for action in &self.actions {
            let m = &mut self.m;
            let outside = escaped(m, &self.values, &action.updates)?;
            let enabled = m.and(reached, &action.witness)?;
            let sources = m.and(&enabled, &outside)?;
            if m.is_false(&sources) {
                continue;
            }
            let post = overlay(&self.values, &action.updates);
            let mut violates_constraint = m.constant(false);
            let constrained = self.keys.counter.iter().chain(&self.keys.pending);
            for &key in constrained.chain([&Q]) {
                let limit = if key == Q { 9 } else { 3 };
                let over = where_value(m, post[key], |value| value > limit)?;
                violates_constraint = m.or(&violates_constraint, &over)?;
            }
            let admitted = m.not(&violates_constraint)?;
            if meet(m, &sources, &admitted)? {
                return failed(format!(
                    "an admitted {} successor escaped the encoding",
                    action.name
                ));
            }
            let holds = invariant(m, &self.keys, &post)?;
            let broken = m.not(&holds)?;
            if meet(m, &sources, &broken)? {
                return failed(format!(
                    "state invariant outside the constraint: {}",
                    action.name
                ));
            }
            occurrences += count::states(m, &sources, &self.variables)?;
        }
        Ok(occurrences)
    }

    /// Checks the refinement of the abstract specification and that every
    /// terminated state reaches detection under weak fairness.
    fn temporal(&mut self, reached: &Bdd) -> Result<Temporal, Failure> {
        // Check TD!Init and every admitted concrete action against TD!Next or
        // stuttering on the three projected variables. For send/receive and
        // deactivate, active/pending already have their abstract updates.
        let early = self.m.and(&self.initial, &self.detected)?;
        let early = self.without(&early, &self.terminated.clone())?;
        if self.some(&early) {
            return failed("abstract Init");
        }
        for action in &self.actions {
            let m = &mut self.m;
            let post = overlay(&self.values, &action.updates);
            let (terminated_after, detected_after) = termination_predicates(m, &self.keys, &post)?;
            let mut allowed = m.equiv(&self.detected, &detected_after)?;
            if action.name == "deactivate" {
                let both = m.equiv(&terminated_after, &detected_after)?;
                allowed = m.or(&allowed, &both)?;
            } else if action.is_system() {
                let both = m.and(&self.terminated, &detected_after)?;
                allowed = m.or(&allowed, &both)?;
            }
            let enabled = m.and(reached, &action.witness)?;
            let refused = m.not(&allowed)?;
            if meet(m, &enabled, &refused)? {
                return failed(format!("abstract Next: {}", action.name));
            }
        }

        // Once all nodes terminate, every environment action is disabled. The
        // token position selects the unique nonstuttering System destination.
        // Weak fairness forces successive steps down the computed distance.
        let universe = self.m.and(reached, &self.terminated)?;
        let detected = self.m.and(&universe, &self.detected)?;
        let mut wins = detected.clone();
        let system: Vec<usize> = (0..self.actions.len())
            .filter(|&index| self.actions[index].is_system())
            .collect();
        let mut rank = 0_usize;
        loop {
            let mut before = self.m.constant(false);
            for &index in &system {
                let sources = self.preimage(&wins, index)?;
                before = self.m.or(&before, &sources)?;
            }
            let previous = self.m.and(&universe, &before)?;
            let previous = self.without(&previous, &wins)?;
            if !self.some(&previous) {
                break;
            }
            wins = self.m.or(&wins, &previous)?;
            rank += 1;
        }
        let unranked = self.without(&universe, &wins)?;
        if self.some(&unranked) {
            rank = rank.max(self.finish_probe_outside_constraint(&unranked)?);
        }
        Ok(Temporal {
            terminated: self.state_count(&universe)?,
            detected: self.state_count(&detected)?,
            rank,
            unranked: self.state_count(&unranked)?,
        })
    }

    /// Follows the system steps from terminated `states` in a ring whose
    /// token count is not clipped by the constraint, and returns the number
    /// of steps until every path has detected termination.
    ///
    /// # Errors
    ///
    /// [`Failure::Check`] if a path reactivates a node, has no enabled
    /// system step, leaves the wider encoding or does not detect within
    /// `3 * n` steps; or an engine stop.
    pub fn finish_probe_outside_constraint(&mut self, states: &Bdd) -> Result<usize, Failure> {
        // The state constraint bounds the graph. The enabledness in WF(System)
        // uses the source action, which can pass the token to q > 9. Follow the
        // actual steps there, stopping each path when detection becomes true.
        let n = self.keys.n;
        let ceiling = i64::try_from(n).map_or(i64::MAX, |nodes| 9 + 3 * (nodes - 1));
        let mut wide = Self::with_ceiling(n, Some(ceiling), self.threads)?;
        // The low endpoint and lower bits coincide in the two encodings.
        let here: Vec<Var> = self.variables.iter().map(|bit| bit.current()).collect();
        let there: Vec<Var> = (self.keys.bits.iter().zip(&wide.keys.bits))
            .flat_map(|(narrow, wider)| wider.iter().take(narrow.len()))
            .map(|bit| bit.current())
            .collect();
        let exported = self.m.native().export_nodes(&here, &[states])?;
        let imported = wide.m.native_mut().import_nodes(&there, &exported)?;
        let [mut frontier] = <[Bdd; 1]>::try_from(imported)
            .map_err(|_| Error::Bug("one exported root is one imported root".to_owned()))?;
        for bit in wide.keys.bits[Q]
            .clone()
            .into_iter()
            .skip(self.keys.bits[Q].len())
        {
            let high = wide.m.current(bit)?;
            frontier = wide.without(&frontier, &high)?;
        }
        let system: Vec<usize> = (0..wide.actions.len())
            .filter(|&index| wide.actions[index].is_system())
            .collect();
        let mut rank = 0;
        while wide.some(&frontier) {
            let awake = wide.without(&frontier, &wide.terminated.clone())?;
            if wide.some(&awake) {
                return failed("probe continuation reactivated a terminated node");
            }
            if rank >= 3 * n {
                return failed("terminated probe did not reach detection");
            }
            let mut destinations = wide.m.constant(false);
            let mut enabled = wide.m.constant(false);
            for &index in &system {
                let action = &wide.actions[index];
                let active = wide.m.and(&frontier, &action.witness)?;
                if wide.m.is_false(&active) {
                    continue;
                }
                // Each enabled action changes position. Check every update is
                // representable before an image can drop an out-of-range result.
                let outside = escaped(&mut wide.m, &wide.values, &action.updates)?;
                if meet(&mut wide.m, &active, &outside)? {
                    return failed("probe continuation outside the proof encoding");
                }
                enabled = wide.m.or(&enabled, &active)?;
                let step = std::slice::from_ref(&wide.steps[index]);
                let image = wide.m.image(&active, step, wide.threads)?;
                destinations = wide.m.or(&destinations, &image)?;
            }
            if enabled != frontier {
                return failed("terminated probe has no enabled system successor");
            }
            frontier = wide.without(&destinations, &wide.detected.clone())?;
            rank += 1;
        }
        Ok(rank)
    }
}

/// What the temporal check reports.
struct Temporal {
    terminated: BigUint,
    detected: BigUint,
    rank: usize,
    unranked: BigUint,
}

/// The directed five-node control of `test_ewd998_probe.py`: a terminated
/// state whose fair token path leaves the graph constraint. Returns the
/// number of states in its cube and the steps to detection, 1 and 9.
///
/// # Errors
///
/// As [`Ring::finish_probe_outside_constraint`].
pub fn directed_probe(threads: usize) -> Result<Json, Failure> {
    let mut ring = Ring::new(5, threads)?;
    let mut values = BTreeMap::from([(POS, 4), (Q, 0), (BLACK, 0)]);
    for (fields, digits) in [
        (&ring.keys.active, [0; 5]),
        (&ring.keys.pending, [0; 5]),
        (&ring.keys.color, [0, 0, 0, 0, 1]),
        (&ring.keys.counter, [-12, 3, 3, 3, 3]),
    ] {
        values.extend(fields.iter().copied().zip(digits));
    }
    let state = ring.state(&values)?;
    let states = ring.state_count(&state)?;
    let steps = ring.finish_probe_outside_constraint(&state)?;
    Ok(Json::object([
        ("nodes", Json::from(5_u64)),
        ("states", Json::from(states)),
        ("steps_to_detection", Json::from(steps)),
    ]))
}

/// Splits a leading decimal integer, with an optional sign, off `text`.
fn integer(text: &str) -> Option<(&str, &str)> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    let length = digits.bytes().take_while(u8::is_ascii_digit).count();
    (length > 0).then(|| text.split_at(text.len() - digits.len() + length))
}

/// The text after `label`, where `label` does not continue a word.
fn after<'a>(text: &'a str, label: &str) -> Option<&'a str> {
    text.match_indices(label)
        .find(|&(at, _)| {
            !text[..at]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
        .map(|(at, _)| &text[at + label.len()..])
}

/// The entries `index :> value` of the function `prefix` in a TLC state.
fn function<'a>(text: &'a str, prefix: &str) -> Option<Vec<(usize, &'a str)>> {
    let body = after(text, &format!("{prefix} = ("))?.split_once(')')?.0;
    body.split("@@")
        .map(|item| {
            let (index, raw) = item.trim().split_once(" :> ")?;
            Some((index.parse().ok()?, raw))
        })
        .collect()
}

impl Ring {
    /// The state a TLC graph label describes.
    fn labelled(&mut self, label: &str) -> Result<Bdd, Failure> {
        let bad = || Failure::Check(format!("unreadable TLC state: {label}"));
        let text: String = serde_json::from_str(label).map_err(|_| bad())?;
        let mut bindings = BTreeMap::new();
        let flags = [("active", &self.keys.active), ("color", &self.keys.color)];
        let numbers = [
            ("counter", &self.keys.counter),
            ("pending", &self.keys.pending),
        ];
        for (flag, (prefix, fields)) in flags
            .into_iter()
            .map(|field| (true, field))
            .chain(numbers.into_iter().map(|field| (false, field)))
        {
            let items = function(&text, prefix).ok_or_else(bad)?;
            if items.len() != fields.len() {
                return Err(bad());
            }
            for (index, raw) in items {
                let value = match (flag, raw) {
                    (true, "\"black\"" | "TRUE") => 1,
                    (true, "\"white\"" | "FALSE") => 0,
                    (false, raw) => raw.parse().map_err(|_| bad())?,
                    _ => return Err(bad()),
                };
                bindings.insert(*fields.get(index).ok_or_else(bad)?, value);
            }
        }
        let record = after(&text, "token = [")
            .and_then(|rest| rest.split_once(']'))
            .ok_or_else(bad)?
            .0;
        let number = |label: &str| {
            let (digits, _) = integer(after(record, label)?)?;
            digits.parse::<i64>().ok()
        };
        bindings.insert(POS, number("pos |-> ").ok_or_else(bad)?);
        bindings.insert(Q, number("q |-> ").ok_or_else(bad)?);
        let color = after(record, "color |-> \"").ok_or_else(bad)?;
        let black = if color.starts_with("black\"") {
            1
        } else if color.starts_with("white\"") {
            0
        } else {
            return Err(bad());
        };
        bindings.insert(BLACK, black);
        self.state(&bindings)
    }
}

/// Compares the two-node ring with the complete TLC graph `dot`: the
/// initial states and the successors of every state must be the same sets.
///
/// # Errors
///
/// [`Failure::Check`] with the first difference, or an engine stop.
pub fn compare_graph(dot: &str, threads: usize) -> Result<Json, Failure> {
    let mut ring = Ring::new(2, threads)?;
    let mut states: BTreeMap<&str, Bdd> = BTreeMap::new();
    let mut initial = BTreeSet::new();
    let mut edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for line in dot.lines() {
        let Some((key, rest)) = integer(line) else {
            continue;
        };
        if let Some((target, tail)) = rest.strip_prefix(" -> ").and_then(integer)
            && tail.chars().next().is_none_or(char::is_whitespace)
        {
            edges.entry(key).or_default().insert(target);
            continue;
        }
        let Some(label) = rest.strip_prefix(" [label=") else {
            continue;
        };
        let mut escape = false;
        let end = label.char_indices().skip(1).find(|&(_, c)| {
            let closes = c == '"' && !escape;
            escape = c == '\\' && !escape;
            closes
        });
        let Some((end, _)) = end.filter(|_| label.starts_with('"')) else {
            continue;
        };
        if states.contains_key(key) {
            return failed(format!("duplicate TLC state declaration: {key}"));
        }
        states.insert(key, ring.labelled(&label[..=end])?);
        if line.contains("style = filled") {
            initial.insert(key);
        }
    }
    let declared = |key: &&str| states.contains_key(key);
    if !edges
        .iter()
        .all(|(source, targets)| declared(source) && targets.iter().all(declared))
    {
        return failed("undeclared TLC edge endpoint");
    }
    let mut reachable = initial.clone();
    let mut pending: Vec<&str> = initial.iter().copied().collect();
    while let Some(key) = pending.pop() {
        for &target in edges.get(key).into_iter().flatten() {
            if reachable.insert(target) {
                pending.push(target);
            }
        }
    }
    if reachable.len() != states.len() {
        return failed("unreachable TLC state declaration");
    }
    let cubes: Vec<&Bdd> = initial.iter().filter_map(|key| states.get(key)).collect();
    let actual_initial = ring.m.any(cubes)?;
    // Every decoded state is one assignment, so they are distinct exactly
    // when their union has as many.
    let union = ring.m.any(states.values())?;
    let distinct = ring.state_count(&union)? == BigUint::from(states.len());
    if ring.initial != actual_initial
        || !distinct
        || states.values().any(|cube| ring.m.is_false(cube))
    {
        return failed("state decoding or initial-state mismatch");
    }
    let mut distinct_edges = 0;
    for (key, cube) in &states {
        let targets = edges.get(key).into_iter().flatten();
        distinct_edges += targets.clone().count();
        let actual = ring
            .m
            .any(targets.filter_map(|target| states.get(target)))?;
        if actual != ring.successors(cube)? {
            return failed(format!("successors differ at TLC state {key}"));
        }
    }
    Ok(Json::object([
        ("states", Json::from(states.len())),
        ("initial", Json::from(initial.len())),
        ("distinct_edges", Json::from(distinct_edges)),
    ]))
}

/// What the command line asks for.
enum Command {
    Row {
        source: PathBuf,
        modules: PathBuf,
        nodes: usize,
        capture: bool,
        skip_engine_check: bool,
    },
    DirectedProbe,
    Graph(PathBuf),
}

/// Reads the command line: the command and the image threads.
fn parse(arguments: Vec<OsString>) -> Result<(Command, usize), Failure> {
    let usage = |text: &str| Failure::Usage(text.to_owned());
    let (mut source, mut modules, mut graph) = (None, None, None);
    let (mut nodes, mut threads, mut probe) = (4, 1, false);
    let (mut capture, mut skip_engine_check) = (false, false);
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        let Some(flag) = argument.to_str().filter(|text| text.starts_with("--")) else {
            if source.replace(PathBuf::from(argument)).is_some() {
                return Err(usage("one source directory"));
            }
            continue;
        };
        let (flag, inline) = match flag.split_once('=') {
            Some((flag, value)) => (flag, Some(OsString::from(value))),
            None => (flag, None),
        };
        if inline.is_none() {
            let toggle = match flag {
                "--directed-probe" => Some(&mut probe),
                "--replay-fixture" => Some(&mut capture),
                "--skip-engine-check" => Some(&mut skip_engine_check),
                _ => None,
            };
            if let Some(toggle) = toggle {
                *toggle = true;
                continue;
            }
        }
        let value = inline
            .or_else(|| arguments.next())
            .ok_or_else(|| Failure::Usage(format!("{flag} needs a value")))?;
        let number = |range: std::ops::RangeInclusive<usize>| {
            (value.to_str())
                .and_then(|text| text.parse().ok())
                .filter(|count| range.contains(count))
                .ok_or_else(|| Failure::Usage(format!("{flag} is out of range")))
        };
        match flag {
            "--modules" => modules = Some(PathBuf::from(value)),
            "--graph" => graph = Some(PathBuf::from(value)),
            "--nodes" => nodes = number(2..=5)?,
            "--image-threads" => threads = number(1..=64)?,
            _ => return Err(Failure::Usage(format!("unknown option {flag}"))),
        }
    }
    if skip_engine_check && !capture {
        return Err(usage("--skip-engine-check requires --replay-fixture"));
    }
    let command = match (source, modules, graph, probe) {
        (Some(source), Some(modules), None, false) => Command::Row {
            source,
            modules,
            nodes,
            capture,
            skip_engine_check,
        },
        (None, None, Some(dot), false) if !capture => Command::Graph(dot),
        (None, None, None, true) if !capture => Command::DirectedProbe,
        _ => {
            return Err(usage(
                "give a source and --modules, --directed-probe or --graph",
            ));
        }
    };
    Ok((command, threads))
}

fn run(arguments: Vec<OsString>) -> Result<String, Failure> {
    let started = Instant::now();
    let (command, threads) = parse(arguments)?;
    let row = match command {
        Command::Row {
            source,
            modules,
            nodes,
            capture,
            skip_engine_check,
        } => {
            admit(&source, &modules)?;
            let mut ring = Ring::new(nodes, threads)?;
            if capture {
                let fixture =
                    capture_ring(&mut ring, &source, &modules, started, skip_engine_check)?;
                return Ok(pyjson::dumps_with(&fixture, Style::COMPACT)?);
            }
            ring.check()?
        }
        Command::DirectedProbe => directed_probe(threads)?,
        Command::Graph(path) => {
            let dot = std::fs::read_to_string(&path)
                .map_err(|error| Failure::Check(format!("{}: {error}", path.display())))?;
            compare_graph(&dot, threads)?
        }
    };
    Ok(pyjson::dumps(&row)?)
}

fn capture_ring(
    ring: &mut Ring,
    source: &Path,
    modules: &Path,
    started: Instant,
    skip_engine_check: bool,
) -> Result<Json, Failure> {
    let bound = Instant::now();
    let check = if skip_engine_check {
        None
    } else {
        let checked = ring.check()?;
        let mut row = Row::new();
        row.insert("verdict", "success");
        for (target, key) in [
            ("distinct", "distinct"),
            ("generated", "generated"),
            ("depth", "depth"),
            ("reachable_bdd_nodes", "final_bdd_nodes"),
        ] {
            let value = checked
                .get(key)
                .ok_or_else(|| Error::Bug(format!("missing ring result {key}")))?;
            row.insert(target, value.clone());
        }
        let duration = bound.elapsed().as_secs_f64();
        let reference = fixture::reference(&row)?;
        let peak_rss_kib = std::fs::read_to_string("/proc/self/status")
            .ok()
            .and_then(|status| {
                status
                    .lines()
                    .find_map(|line| line.strip_prefix("VmHWM:"))?
                    .split_ascii_whitespace()
                    .next()?
                    .parse()
                    .ok()
            });
        Some((duration, reference, peak_rss_kib))
    };
    let name = |path: &Path| {
        path.file_name()
            .unwrap_or(path.as_os_str())
            .to_string_lossy()
            .into_owned()
    };
    let model = Json::object([
        ("module", Json::from(name(source))),
        ("config", Json::from(name(modules))),
        ("encoding", Json::from("ewd998-ring")),
        ("order_by_path", Json::from(false)),
        ("single_partition", Json::from(false)),
        ("ring_nodes", Json::from(ring.keys.n)),
    ]);
    let engine = fixture::engine_metadata(1 << 30, (bound - started).as_secs_f64(), check);
    Ok(fixture::capture(ring.replay_body()?, model, engine, false)?)
}

fn main() -> ExitCode {
    match run(std::env::args_os().skip(1).collect()) {
        Ok(row) => {
            println!("{row}");
            ExitCode::SUCCESS
        }
        Err(Failure::Usage(text)) => {
            eprintln!("{USAGE}\nerror: {text}");
            ExitCode::from(2)
        }
        Err(failure) => {
            eprintln!("error: {failure}");
            ExitCode::FAILURE
        }
    }
}
