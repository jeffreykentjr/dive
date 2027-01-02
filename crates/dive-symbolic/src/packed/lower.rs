//! Lowering a bound model to a packed program.
//!
//! [`bind()`] binds a document as `compiled.py` does, a source model of at
//! most [`STATE_BIT_LIMIT`] state bits, and [`lower`] turns it into a
//! [`Program`]: the packed positions, the initial rows, one guarded update
//! per action witness, the checked invariants and, on a 64-bit word, the
//! orbit ranks. Every refusal is the Python generator's, in its order.
//!
//! Ported from `scripts/symbolic/packed_codegen.py` (`Rust.__init__`,
//! `edge`, `action`, `emit`, `orbit_ranks`) and the bind of
//! `scripts/symbolic/compiled.py` (`emit_worker`).

use std::collections::{BTreeMap, HashSet};

use dive_bdd::{BddNode, Var};

use super::checked::{Checks, Failure};
use super::permutation;
use super::program::{Action, Dag, Edge, Escape, Node, Program, Property};
use super::rank;
use super::search::MEMORY_EXHAUSTED;
use super::word::{Packed, Wide};
use crate::allocate::{Plan, TableOrder};
use crate::bdd::{Bdd, Bit, Manager};
use crate::bind::{self, Answered, Request};
use crate::dialect::Base;
use crate::encode::{INIT_LIMIT, TOO_MANY_INITIAL};
use crate::error::{Error, StopReason, require};
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::model::{Bound, Cx, Effect, Escaped};
use crate::ordered::OrderedMap;
use crate::symmetry::permuted::{self, Permuted};

/// The most state bits the bind allocates for a packed program.
pub const STATE_BIT_LIMIT: u32 = 63;

/// The most state bits of a checked search, which takes a wider word past
/// [`STATE_BIT_LIMIT`].
pub const CHECKED_BIT_LIMIT: u32 = Wide::BITS;

/// The most decision nodes the generator emits, over all actions and
/// invariants.
pub const NODE_LIMIT: usize = 65_536;

/// The most actions a program may have after lowering. See [`lower_weighted`].
pub const ACTION_LIMIT: u64 = 512;

/// The most decision nodes and actions of a checked search. They bound the
/// memory of its program: a state reads one path of each diagram, however
/// many nodes it has.
pub const CHECKED_NODE_LIMIT: usize = 1 << 20;

/// See [`CHECKED_NODE_LIMIT`].
pub const CHECKED_ACTION_LIMIT: u64 = 1 << 14;

/// The most symmetry lanes a program may have.
pub const ROLE_LIMIT: usize = 6;

/// The widest fixed part and lane of a 64-bit program: narrower than this.
pub const RANK_WIDTH_LIMIT: u32 = 16;

/// The largest exact orbit membership bitset: 8 GiB.
pub const MEMBERSHIP_LIMIT: u128 = 1 << 36;

/// The allocation plan of [`bind()`]: `SourceModel`'s defaults with the
/// packed limit of [`STATE_BIT_LIMIT`] bits.
#[must_use]
pub const fn plan() -> Plan {
    Plan {
        order_by_path: false,
        table_order: Some(TableOrder::Inner),
        state_bit_limit: STATE_BIT_LIMIT,
        conjuncts: false,
    }
}

/// Binds `input` for a packed program:
/// `SourceModel(document, type_invariant, manager, state_bit_limit=63)`,
/// with no value-permutation retry.
///
/// # Errors
///
/// A refusal of the model, among them `finite layout exceeds 63 state bits
/// at ...`, or a stop.
pub fn bind(
    manager: &mut Manager,
    input: &SymbolicInput,
    type_invariant: Option<&str>,
    limits: &Limits,
) -> Result<Bound, Error> {
    bind_program(manager, input, type_invariant, limits, None, false)
}

/// Bind a packed search with the verified value-permutation fallback.
/// An update leaving the layout records its sources for the search.
/// The flat [`Program`] cannot carry these maps, so only a checked search
/// can use this entry point.
///
/// # Errors
/// As [`bind()`], including any refusal of the symmetry proof;
/// [`Error::Answered`] once `answered` says so.
pub fn bind_checked(
    manager: &mut Manager,
    input: &SymbolicInput,
    type_invariant: Option<&str>,
    limits: &Limits,
    answered: Option<Answered<'_>>,
) -> Result<Bound, Error> {
    bind_program(manager, input, type_invariant, limits, answered, true)
}

fn bind_program(
    manager: &mut Manager,
    input: &SymbolicInput,
    type_invariant: Option<&str>,
    limits: &Limits,
    answered: Option<Answered<'_>>,
    checked: bool,
) -> Result<Bound, Error> {
    let request = Request {
        input,
        type_invariant,
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: checked,
    };
    let state_bit_limit = if checked {
        CHECKED_BIT_LIMIT
    } else {
        STATE_BIT_LIMIT
    };
    let plan = Plan {
        state_bit_limit,
        conjuncts: checked,
        ..plan()
    };
    match bind::build_model(manager, &request, &Base, plan, limits, answered) {
        Err(Error::NeedsValuePermutation(_)) if checked => permuted::bind_capped(
            manager,
            &request,
            limits,
            (state_bit_limit, checked),
            answered,
        ),
        model => Ok(Bound {
            model: model?,
            dialect: Box::new(Base),
        }),
    }
}

/// Could an action from a legal row leave this layout? The packed search
/// checks the recorded sources on expansion. An inferred layout may also
/// represent the destination and permit a counterexample.
///
/// # Errors
/// A resource stop while checking the source predicate.
pub fn may_leave(cx: &mut Cx<'_>) -> Result<bool, Error> {
    if !cx.model.has_invalid(cx.manager) {
        return Ok(false);
    }
    let legal = crate::branches::legal_codes(cx)?;
    cx.model.leaves_layout(cx.manager, &legal)
}

/// The nodes up to which [`joined`] puts terms into one diagram.
const JOINED_NODES: usize = 1024;

/// The rows where `guard` and `predicate` both hold, when these two and their
/// join have at most [`JOINED_NODES`] nodes each.
fn within(manager: &mut Manager, guard: &Bdd, predicate: &Bdd) -> Result<Option<Bdd>, Error> {
    if manager.is_true(guard) {
        return Ok(Some(predicate.clone()));
    }
    for part in [guard, predicate] {
        if manager.dag_size_within(part, JOINED_NODES)?.is_none() {
            return Ok(None);
        }
    }
    let both = manager.and(guard, predicate)?;
    let size = manager.dag_size_within(&both, JOINED_NODES)?;
    Ok(size.map(|_| both))
}

/// Diagrams that hold together where one of `terms` holds. Neighbors share
/// one while it stays small, so that a row reads few of them. One diagram
/// for all can need exponentially more nodes than the terms.
fn joined(manager: &mut Manager, terms: Vec<Bdd>) -> Result<Vec<Bdd>, Error> {
    let mut groups: Vec<Bdd> = Vec::new();
    for term in terms {
        if let Some(last) = groups.last_mut() {
            let union = manager.or(last, &term)?;
            if manager.dag_size(&union)? <= JOINED_NODES {
                *last = union;
                continue;
            }
        }
        groups.push(term);
    }
    Ok(groups)
}

/// The packed positions of a model and the running node count: the state
/// of the Python generator's `Rust` object.
pub(crate) struct Lowering {
    /// The packed position of each model bit, by bit.
    positions: Vec<Option<u32>>,
    /// The word size.
    word: u32,
    /// Decision nodes emitted so far.
    total: usize,
    /// The most it may emit, and the refusal past them.
    limit: (usize, &'static str),
}

/// The refusal past [`NODE_LIMIT`].
const TOO_MANY_NODES: &str = "generated decision DAG exceeds 65536 nodes";

const TOO_MANY_ACTIONS: &str = "generated worker exceeds 512 action witnesses";

/// The refusals past [`CHECKED_NODE_LIMIT`] and [`CHECKED_ACTION_LIMIT`].
const TOO_MANY_CHECKED_NODES: &str = "compiled decision diagrams exceed 1048576 nodes";
const TOO_MANY_GIVEN_NODES: &str = "compiled decision diagrams exceed the node limit given";
const TOO_MANY_CHECKED_ACTIONS: &str = "compiled search exceeds 16384 action witnesses";

impl Lowering {
    /// A lowering of more predicates on the rows of `program`, with a node
    /// `limit` of its own.
    pub(crate) fn over<W>(
        program: &Program<W>,
        limit: (usize, &'static str),
    ) -> Result<Self, Error> {
        let mut positions = Vec::new();
        for (position, bit) in (0_u32..).zip(&program.bits) {
            let index = usize::try_from(bit.0).map_err(|_| too_many_bits())?;
            if positions.len() <= index {
                positions.resize(index + 1, None);
            }
            positions[index] = Some(position);
        }
        Ok(Self {
            positions,
            word: program.word,
            total: 0,
            limit,
        })
    }

    /// The packed position of `bit`.
    fn position(&self, bit: Bit) -> Result<u32, Error> {
        usize::try_from(bit.0)
            .ok()
            .and_then(|index| self.positions.get(index).copied().flatten())
            .ok_or_else(|| Error::Bug(format!("b{} is not a packed state bit", bit.0)))
    }

    /// The packed position a decision variable reads.
    fn var_position(&self, var: Var) -> Result<u32, Error> {
        match Bit::of(var) {
            (bit, false) => self.position(bit),
            (bit, true) => Err(Error::Bug(format!(
                "a packed decision reads b{}_next",
                bit.0
            ))),
        }
    }

    /// `Rust.edge`: the edge of `f` in `dag`, adding the nodes it needs.
    /// The walk descends one level per call (and one more for a
    /// complement), so it is at most twice as deep as the layout has bits.
    pub(crate) fn edge(
        &mut self,
        manager: &mut Manager,
        f: &Bdd,
        memo: &mut OrderedMap<Bdd, u32>,
        dag: &mut Dag,
    ) -> Result<Edge, Error> {
        if manager.is_true(f) {
            return Ok(Edge::Const(true));
        }
        if manager.is_false(f) {
            return Ok(Edge::Const(false));
        }
        if manager.is_complemented(f)? {
            let regular = manager.not(f)?;
            return Ok(match self.edge(manager, &regular, memo, dag)? {
                Edge::Node { index, negated } => Edge::Node {
                    index,
                    negated: !negated,
                },
                Edge::Const(value) => Edge::Const(!value),
            });
        }
        if let Some(&index) = memo.get(f) {
            return Ok(Edge::Node {
                index,
                negated: false,
            });
        }
        let BddNode::Inner { var, low, high } = manager.node(f)? else {
            return Err(Error::Bug("a nonconstant terminal".to_owned()));
        };
        let position = self.var_position(var)?;
        let low = self.edge(manager, &low, memo, dag)?;
        let high = self.edge(manager, &high, memo, dag)?;
        let index = u32::try_from(dag.nodes.len())
            .map_err(|_| Error::Bug("too many decision nodes".to_owned()))?;
        memo.insert(f.clone(), index);
        dag.nodes.push(Node {
            position,
            low,
            high,
        });
        self.total += 1;
        require(self.total <= self.limit.0, self.limit.1)?;
        Ok(Edge::Node {
            index,
            negated: false,
        })
    }

    /// The function `f` as its own diagram, for a predicate on rows.
    fn predicate(&mut self, manager: &mut Manager, f: &Bdd) -> Result<(Dag, Edge), Error> {
        let mut dag = Dag::default();
        let holds = self.edge(manager, f, &mut OrderedMap::new(), &mut dag)?;
        Ok((dag, holds))
    }

    /// The rows where the guard and the predicate of one of `terms` hold. A
    /// pair whose join is small ([`within`]) becomes part of a diagram that
    /// other terms share, since each row reads every diagram. The predicates
    /// under any other guard are read only where it holds.
    fn escapes(&mut self, manager: &mut Manager, terms: Escaped) -> Result<Vec<Escape>, Error> {
        let mut whole = Vec::new();
        let mut guarded: OrderedMap<Bdd, Vec<Bdd>> = OrderedMap::new();
        for (guard, predicate) in terms {
            match within(manager, &guard, &predicate)? {
                Some(both) if manager.is_false(&both) => {}
                Some(both) => whole.push(both),
                None => guarded.get_or_insert_with(guard, Vec::new).push(predicate),
            }
        }
        let mut escapes = Vec::new();
        if !whole.is_empty() {
            escapes.push(Escape {
                guard: None,
                outside: self.outside(manager, whole)?,
            });
        }
        for (guard, outside) in guarded.iter() {
            escapes.push(Escape {
                guard: Some(self.predicate(manager, guard)?),
                outside: self.outside(manager, outside.clone())?,
            });
        }
        Ok(escapes)
    }

    /// Diagrams of the rows where one of `predicates` holds.
    fn outside(
        &mut self,
        manager: &mut Manager,
        predicates: Vec<Bdd>,
    ) -> Result<Vec<(Dag, Edge)>, Error> {
        joined(manager, predicates)?
            .iter()
            .map(|predicate| self.predicate(manager, predicate))
            .collect()
    }

    fn checks<W: Packed>(
        &mut self,
        manager: &mut Manager,
        model: &crate::model::Model,
        group: Option<&Permuted>,
        checks: Option<&mut Checks<W>>,
    ) -> Result<(), Error> {
        let Some(checks) = checks else {
            require(
                group.is_none(),
                "value permutations need a checked packed search",
            )?;
            return require(
                model.init_properties.is_empty() && model.step_violations.is_empty(),
                "properties need a checked packed search",
            );
        };
        if let Some(group) = group {
            require(
                model.roles.is_empty(),
                "mixed packed symmetry representations",
            )?;
            require(
                !group.permutations().is_empty(),
                "unverified value permutations",
            )?;
            checks.permutations = permutation::compile(self, manager, group)?;
        }
        checks.invariant = self.failures(manager, &model.invariant_partials)?;
        for partial in &model.ordered_partials {
            // The program leaves out the properties that hold everywhere.
            let after = model.properties.iter().take(partial.after);
            let after = after.filter(|(_, holds)| !manager.is_true(holds)).count();
            let (dag, root) = self.predicate(manager, &partial.bad)?;
            checks.invariant.push(Failure {
                reason: partial.reason.clone(),
                dag,
                root,
                after,
            });
        }
        checks.action = self.failures(manager, &model.action_partials)?;
        checks.initial = self.properties(manager, &model.init_properties)?;
        require(
            u64::try_from(model.excluded_effects.len()).is_ok_and(|n| n <= CHECKED_ACTION_LIMIT),
            TOO_MANY_CHECKED_ACTIONS,
        )?;
        for (guard, effect) in &model.excluded_effects {
            checks.excluded.push(self.action(manager, guard, effect)?);
        }
        let mut breaking: BTreeMap<usize, Bdd> = BTreeMap::new();
        for step in &model.step_violations {
            let action = self.action(manager, &step.guard, &step.effect)?;
            checks.breaking.push((step.property, action));
            let guard = match breaking.get(&step.property) {
                Some(earlier) => manager.or(earlier, &step.guard)?,
                None => step.guard.clone(),
            };
            breaking.insert(step.property, guard);
        }
        // A step that breaks several properties is named by the first.
        checks.breaking.sort_by_key(|(property, _)| *property);
        for (index, guard) in breaking {
            let unbroken = manager.not(&guard)?;
            let (dag, holds) = self.predicate(manager, &unbroken)?;
            checks.unbroken.push(Property { index, dag, holds });
        }
        Ok(())
    }

    fn failures(
        &mut self,
        manager: &mut Manager,
        recorded: &OrderedMap<String, Bdd>,
    ) -> Result<Vec<Failure>, Error> {
        let mut failures = Vec::new();
        for (reason, bad) in recorded.iter() {
            if !manager.is_false(bad) {
                let (dag, root) = self.predicate(manager, bad)?;
                failures.push(Failure {
                    reason: reason.clone(),
                    dag,
                    root,
                    after: 0,
                });
            }
        }
        Ok(failures)
    }

    /// The checked invariants that some row can violate.
    fn properties(
        &mut self,
        manager: &mut Manager,
        model: &[(String, Bdd)],
    ) -> Result<Vec<Property>, Error> {
        let mut properties = Vec::new();
        for (index, (name, root)) in model.iter().enumerate() {
            // The entries of one invariant count as one finding.
            let index = model
                .iter()
                .position(|(first, _)| first == name)
                .unwrap_or(index);
            let (dag, holds) = self.predicate(manager, root)?;
            if holds != Edge::Const(true) {
                properties.push(Property { index, dag, holds });
            }
        }
        Ok(properties)
    }

    /// Check the action cap before lowering any DAG, as for a flat program.
    fn actions<W: Packed>(
        &mut self,
        manager: &mut Manager,
        effects: &OrderedMap<(Bdd, Effect), u64>,
        weighted: bool,
        (limit, too_many): (u64, &'static str),
    ) -> Result<(Vec<Action<W>>, Vec<u64>), Error> {
        let total = effects
            .values()
            .copied()
            .try_fold(0_u64, u64::checked_add)
            .ok_or_else(|| Error::refusal(too_many))?;
        let compact = total > ACTION_LIMIT;
        if compact {
            let distinct = effects.values().filter(|&&n| n > 0).count();
            require(
                weighted && u64::try_from(distinct).is_ok_and(|n| n <= limit),
                too_many,
            )?;
        }
        let mut actions = Vec::new();
        let mut weights = Vec::new();
        for ((guard, effect), &count) in effects.iter() {
            if compact && count > 0 {
                actions.push(self.action(manager, guard, effect)?);
                weights.push(count);
            } else {
                for _ in 0..count {
                    actions.push(self.action(manager, guard, effect)?);
                }
            }
        }
        Ok((actions, weights))
    }

    /// `Rust.action`: one guarded update. Adjacent destination bits that
    /// copy a contiguous source field move together.
    pub(crate) fn action<W: Packed>(
        &mut self,
        manager: &mut Manager,
        guard: &Bdd,
        effect: &Effect,
    ) -> Result<Action<W>, Error> {
        let mut memo = OrderedMap::new();
        let mut dag = Dag::default();
        let condition = self.edge(manager, guard, &mut memo, &mut dag)?;
        let guard_nodes = dag.nodes.len();
        let mut copies: BTreeMap<u32, W> = BTreeMap::new();
        let mut set = W::default();
        let mut written = W::default();
        let mut compute = Vec::new();
        // The effect is in the string order of the bits' names, as
        // `sorted(updates)` is.
        for (target, root) in effect.iter() {
            let index = self.position(*target)?;
            written |= W::bit(index);
            if manager.is_true(root) {
                set |= W::bit(index);
            } else if manager.is_false(root) {
                // Cleared by `keep`.
            } else if let Some(source) = literal(manager, root)? {
                let source = self.position(source)?;
                let shift = (index + self.word - source) % self.word;
                *copies.entry(shift).or_default() |= W::bit(source);
            } else {
                let function = self.edge(manager, root, &mut memo, &mut dag)?;
                compute.push((index, function));
            }
        }
        Ok(Action {
            dag,
            guard_nodes,
            guard: condition,
            keep: W::ones(self.word) & written.inverse(),
            set,
            copies: copies.into_iter().collect(),
            compute,
        })
    }
}

/// The bit `f` is when `f` is a positive current-state literal
/// (`root == self.model.b.var(root.var)`).
fn literal(manager: &mut Manager, f: &Bdd) -> Result<Option<Bit>, Error> {
    let BddNode::Inner { var, .. } = manager.node(f)? else {
        return Ok(None);
    };
    let (bit, next) = Bit::of(var);
    if next {
        return Ok(None);
    }
    Ok((*f == manager.current(bit)?).then_some(bit))
}

/// The value of a point over packed positions, read as an integer
/// (`Rust.rank`).
fn word_of<W: Packed>(point: &[bool]) -> W {
    (0_u32..)
        .zip(point)
        .filter(|(_, set)| **set)
        .fold(W::default(), |word, (position, _)| word | W::bit(position))
}

/// The rows of the states of `initial` over `bits`, each once. An `Init` built
/// as a predicate can hold more of them than memory does, so they are counted
/// first.
///
/// # Errors
///
/// The refusal [`TOO_MANY_INITIAL`] where the limits give nothing for larger
/// values; a stop, also for more rows than [`Limits::initial_rows`].
fn initial_rows<W: Packed>(
    manager: &Manager,
    initial: &Bdd,
    bits: &[Bit],
    limits: &Limits,
) -> Result<Vec<W>, Error> {
    let states = manager.sat_count(initial, bits)?;
    if limits.large_values == 0 {
        require(
            states <= num_bigint::BigUint::from(INIT_LIMIT),
            TOO_MANY_INITIAL,
        )?;
    }
    let count = usize::try_from(&states)
        .ok()
        .filter(|count| *count <= limits.initial_rows(size_of::<W>()));
    let mut rows = Vec::new();
    if count.is_none_or(|count| rows.try_reserve_exact(count).is_err()) {
        // A larger limit can answer the question.
        return Err(Error::Stopped(StopReason::Budget(format!(
            "{MEMORY_EXHAUSTED}: the compiled search lists the initial states, and {states} of \
             them take more than the limit leaves"
        ))));
    }
    let mut tests: Vec<(Bit, W)> = (0_u32..)
        .zip(bits)
        .map(|(position, bit)| (*bit, W::bit(position)))
        .collect();
    tests.sort_unstable_by_key(|(bit, _)| *bit);
    list_rows(manager, initial, &tests, W::default(), limits, &mut rows)?;
    Ok(rows)
}

/// Adds to `rows` the states of `set` over `tests`, which are in variable
/// order, each joined with `row`.
fn list_rows<W: Packed>(
    manager: &Manager,
    set: &Bdd,
    tests: &[(Bit, W)],
    row: W,
    limits: &Limits,
    rows: &mut Vec<W>,
) -> Result<(), Error> {
    if manager.is_false(set) {
        return Ok(());
    }
    let Some(((bit, mark), rest)) = tests.split_first() else {
        if !manager.is_true(set) {
            return Err(Error::Bug("Init depends on more than the state".to_owned()));
        }
        if rows.len().is_multiple_of(ROWS_PER_POLL) {
            limits.check()?;
        }
        rows.push(row);
        return Ok(());
    };
    let (low, high) = match manager.node(set)? {
        BddNode::Inner { var, low, high } if var == bit.current() => (low, high),
        _ => (set.clone(), set.clone()),
    };
    list_rows(manager, &low, rest, row, limits, rows)?;
    list_rows(manager, &high, rest, row | *mark, limits, rows)
}

/// How many initial states are listed between two looks at the limits.
const ROWS_PER_POLL: usize = 1 << 12;

/// A search program with exact action multiplicities, created by
/// [`lower_weighted`] or converted from a flat [`Program`].
#[derive(Debug)]
pub struct WeightedProgram<W = u64> {
    pub(super) program: Program<W>,
    /// Empty for flat programs, otherwise one positive weight per action.
    pub(super) weights: Vec<u64>,
}

impl<W> From<Program<W>> for WeightedProgram<W> {
    fn from(program: Program<W>) -> Self {
        Self {
            program,
            weights: Vec::new(),
        }
    }
}

impl<W> WeightedProgram<W> {
    /// The packed layout and actions for sizing and witness reconstruction.
    /// Repeated copies of an action add no edges to a shortest path. Use
    /// [`Self::search_within`] to count all their generated successors.
    #[must_use]
    pub fn replay_program(&self) -> &Program<W> {
        &self.program
    }
}

/// Lowers for compiled search. Above [`ACTION_LIMIT`] expanded witnesses,
/// emit one action per distinct guard and effect in first-occurrence order.
/// The corresponding weight is the length of its run in [`lower`].
///
/// ```
/// # use dive_symbolic::{Error, model::Cx, packed::lower::lower_weighted};
/// # fn run(cx: &mut Cx<'_>) -> Result<(), Error> {
/// let program = lower_weighted(cx)?;
/// let result = program.search_within(1, 100_000, cx.limits)?;
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// As [`lower`], applying the action and node limits to the emitted program.
pub fn lower_weighted(cx: &mut Cx<'_>) -> Result<WeightedProgram, Error> {
    lower_program(cx, true, None)
}

/// The packed program of the bound model (`Rust(model).emit(..)`).
///
/// # Errors
///
/// The generator's refusals, in its order: `expected one to 63 state bits`,
/// `too many symmetry lanes`,
/// `unequal compiled symmetry lanes`, `generated worker exceeds 512 action
/// witnesses`, `generated decision DAG exceeds 65536 nodes`, then on a
/// 64-bit word with two symmetric lanes `wide compiled states require fixed
/// fields and symmetry lanes narrower than 16 bits`, `asymmetric projected
/// compiled ranks` and `exact dense orbit membership exceeds 8 GiB`. Or a
/// stop.
pub fn lower(cx: &mut Cx<'_>) -> Result<Program, Error> {
    Ok(lower_program(cx, false, None)?.program)
}

fn check_width<W: Packed>(
    model: &crate::model::Model,
    width: u32,
    checked: bool,
) -> Result<(), Error> {
    // A checked model without state bits has just one possible word, 0.
    // The initial predicate can still exclude it. Keep the generator's
    // original admission rules for plain and weighted programs.
    let singleton = checked && !model.names.is_empty() && !model.symmetry && model.roles.is_empty();
    // The generator leaves the top bit of its word free.
    require(
        (width > 0 || singleton) && (width < 64 || (width <= W::BITS && W::BITS > 64)),
        "expected one to 63 state bits",
    )?;
    require(
        width < 64 || model.roles.len() < 2,
        "symmetry over more than 63 state bits",
    )
}

/// The most decision nodes and actions of a program, with the refusal past
/// each. `checked` is the node limit of a checked search.
fn program_limits(checked: Option<usize>) -> ((usize, &'static str), (u64, &'static str)) {
    let actions = (CHECKED_ACTION_LIMIT, TOO_MANY_CHECKED_ACTIONS);
    match checked {
        Some(CHECKED_NODE_LIMIT) => ((CHECKED_NODE_LIMIT, TOO_MANY_CHECKED_NODES), actions),
        Some(nodes) => ((nodes, TOO_MANY_GIVEN_NODES), actions),
        None => (
            (NODE_LIMIT, TOO_MANY_NODES),
            (ACTION_LIMIT, TOO_MANY_ACTIONS),
        ),
    }
}

/// The packed position of each model bit, by bit.
fn positions(width: u32, bits: &[Bit]) -> Result<Vec<Option<u32>>, Error> {
    let mut positions = vec![None; usize::try_from(width).map_err(|_| too_many_bits())?];
    for (position, bit) in (0_u32..).zip(bits) {
        let slot = usize::try_from(bit.0)
            .ok()
            .and_then(|index| positions.get_mut(index))
            .ok_or_else(|| Error::Bug(format!("b{} is not a state bit", bit.0)))?;
        *slot = Some(position);
    }
    Ok(positions)
}

pub(super) fn lower_program<W: Packed>(
    cx: &mut Cx<'_>,
    weighted: bool,
    checked: Option<(&mut Checks<W>, usize)>,
) -> Result<WeightedProgram<W>, Error> {
    let (checks, nodes) = checked.unzip();
    // Flat programs do not carry fault guards. Checking one representative
    // of an orbit needs a proof that every failure respects symmetry, which
    // only the proof over value permutations gives.
    if checks.is_none() || (cx.model.symmetry && Permuted::of(cx.dialect).is_none()) {
        cx.model
            .require_no_partials(cx.manager, "compiled search")?;
    }
    let model = &*cx.model;
    let manager = &mut *cx.manager;

    if checks.is_none() {
        model.doc.require_unconstrained_actions()?;
    }
    // `Rust.__init__`: the fields outside the lanes, then the lanes.
    let roles: HashSet<Bit> = model.roles.iter().flatten().copied().collect();
    let mut bits: Vec<Bit> = model
        .variables()
        .filter(|bit| !roles.contains(bit))
        .collect();
    let fixed = u32::try_from(bits.len()).map_err(|_| too_many_bits())?;
    bits.extend(model.roles.iter().flatten().copied());
    let width = u32::try_from(bits.len()).map_err(|_| too_many_bits())?;
    let word = if width <= 32 { 32 } else { W::BITS };
    let (limit, action_limit) = program_limits(nodes);
    let mut lowering = Lowering {
        positions: positions(model.width, &bits)?,
        word,
        total: 0,
        limit,
    };

    // `emit`.
    check_width::<W>(model, width, checks.is_some())?;
    require(model.roles.len() <= ROLE_LIMIT, "too many symmetry lanes")?;
    let lane_widths: HashSet<usize> = model.roles.iter().map(Vec::len).collect();
    require(
        model.roles.is_empty() || lane_widths.len() == 1,
        "unequal compiled symmetry lanes",
    )?;
    let mut initials = initial_rows(manager, &model.initial, &bits, cx.limits)?;
    initials.sort_unstable();
    let (actions, weights) = lowering.actions(manager, &model.effects, weighted, action_limit)?;
    let properties = lowering.properties(manager, &model.properties)?;
    lowering.checks(manager, model, Permuted::of(cx.dialect), checks)?;
    let constraint = if manager.is_true(&model.constraint) {
        None
    } else {
        Some(lowering.predicate(manager, &model.constraint)?)
    };
    let escape = lowering.escapes(manager, model.invalid_terms(manager))?;
    let lane = model
        .roles
        .first()
        .map_or(Ok(0), |lane| u32::try_from(lane.len()))
        .map_err(|_| too_many_bits())?;
    let (ranks, membership_bits) = if word == 32 {
        (None, 1_u64 << width)
    } else if model.symmetry && model.roles.len() >= 2 {
        let (ranks, capacity) = orbit_ranks(cx, &bits, fixed, lane)?;
        (Some(ranks), capacity)
    } else {
        // No orbits to rank: the search keeps the rows it reaches.
        (None, 0)
    };
    let model = &*cx.model;
    let program = Program {
        bits,
        word,
        fixed,
        roles: model.roles.len(),
        lane,
        check_deadlock: model.doc.check_deadlock,
        constraint,
        escape,
        initial_generated: u64::try_from(&model.initial_generated)
            .map_err(|_| Error::Bug("more than 2^64 Init witnesses".to_owned()))?,
        initials,
        actions,
        properties,
        ranks,
        membership_bits,
        decision_nodes: lowering.total,
    };
    Ok(WeightedProgram { program, weights })
}

fn too_many_bits() -> Error {
    Error::Bug("a packed layout exceeds 32-bit positions".to_owned())
}

/// `Rust.orbit_ranks`: the rank tables of a 64-bit program and its
/// membership capacity.
fn orbit_ranks(
    cx: &mut Cx<'_>,
    bits: &[Bit],
    fixed: u32,
    lane: u32,
) -> Result<(super::program::Ranks, u64), Error> {
    let model = &*cx.model;
    let manager = &mut *cx.manager;
    let roles = &model.roles;
    require(
        fixed < RANK_WIDTH_LIMIT && 0 < lane && lane < RANK_WIDTH_LIMIT,
        "wide compiled states require fixed fields and symmetry lanes narrower than 16 bits",
    )?;
    let properties: Vec<&Bdd> = model.properties.iter().map(|(_, root)| root).collect();
    let legal = manager.conjunction(properties)?;

    let mut projected_words = |fields: &[Bit]| -> Result<Vec<u64>, Error> {
        let kept: HashSet<Bit> = fields.iter().copied().collect();
        let others: Vec<Var> = bits
            .iter()
            .filter(|bit| !kept.contains(bit))
            .map(|bit| bit.current())
            .collect();
        let projected = manager.exist(&legal, &others)?;
        let mut words = Vec::new();
        for point in manager.pick_iter(&projected, fields)? {
            words.push(word_of(&point?));
        }
        words.sort_unstable();
        Ok(words)
    };
    let fixed_bits = bits
        .get(..usize::try_from(fixed).map_err(|_| too_many_bits())?)
        .ok_or_else(too_many_bits)?;
    let fixed_words = projected_words(fixed_bits)?;
    let first = roles.first().map_or(&[][..], Vec::as_slice);
    let lane_words = projected_words(first)?;
    for other in roles.iter().skip(1) {
        require(
            projected_words(other)? == lane_words,
            "asymmetric projected compiled ranks",
        )?;
    }
    // Sorted lane ordinals form a multiset of the projected lane values.
    let count = |n: usize| u128::try_from(n).map_err(|_| too_many_bits());
    let multisets = rank::binomial(
        count(lane_words.len())? + count(roles.len())? - 1,
        count(roles.len())?,
    );
    let capacity =
        multisets.and_then(|multisets| multisets.checked_mul(count(fixed_words.len()).ok()?));
    let capacity = match capacity {
        Some(capacity) if capacity <= MEMBERSHIP_LIMIT => capacity,
        _ => {
            return Err(Error::refusal("exact dense orbit membership exceeds 8 GiB"));
        }
    };
    let ranks = rank::ranks(fixed, lane, roles.len(), &fixed_words, &lane_words)?;
    let capacity = u64::try_from(capacity).map_err(|_| too_many_bits())?;
    Ok((ranks, capacity))
}
