//! Temporal properties over the states a packed search reached.
//!
//! The atoms of a property are read as the symbolic search reads them, over
//! the program's (guard, effect) pairs. Every predicate is then lowered to
//! one shared decision diagram on packed rows, and
//! [`cycle`](crate::packed::cycle) searches the explicit graph.
//!
//! An atom is read over a set of states that holds the graph: the states of
//! the layout that satisfy the constraint and the invariants, which the
//! search has checked, or exactly the reached states when there are at most
//! [`EXACT_STATES`] and their steps need the smaller decision diagrams. An
//! operator that is undefined in one of the former need not be so in a reached
//! state. A refusal is therefore tried again over the reached states.

use std::cell::Cell;
use std::collections::{BTreeSet, HashSet};

use super::{
    Component, Cond, Edge, Lasso, Property, Refuted, Truth, atoms, condition, cycle_ending, held,
};
use crate::bdd::{Bdd, Bit};
use crate::error::{Error, require};
use crate::model::{Cx, Effect};
use crate::ordered::OrderedMap;
use crate::packed::checked::CheckedProgram;
use crate::packed::cycle::{self, Moves, Obligation, Search, Word};
use crate::packed::graph::{Graph, Reached, Room, longest};
use crate::packed::lower::Lowering;
use crate::packed::program::{Action, Dag, Edge as Root};
use crate::packed::word::Packed;
use crate::property::infer;
use crate::report::{Ending, Row};
use crate::witness::Trace;

/// The most decision nodes one property is lowered to.
pub const NODE_LIMIT: usize = 1 << 20;

const TOO_MANY_NODES: &str = "generated temporal decision DAG exceeds 1048576 nodes";

/// The most reached states whose exact set an atom is read over.
pub const EXACT_STATES: u32 = 1 << 17;

/// The most states of a behavior that the independent validator replays.
const WORD_LIMIT: u64 = 1_000_000;

/// An invariant stays out of the set of states an atom is read over when it
/// would grow the diagram of that set past this.
const DOMAIN_NODES: usize = 100_000;

/// The graph of a closed packed search, for its temporal properties.
pub struct Explicit<'a, W = u64> {
    program: &'a CheckedProgram<W>,
    graph: Graph<W>,
    initial: Vec<u32>,
    effects: Vec<(Bdd, Effect)>,
    actions: Vec<Action<W>>,
    room: Room,
}

/// A set of states with the edges between them.
struct Domain {
    states: Bdd,
    edges: Vec<Edge>,
}

impl Domain {
    /// The nodes of the diagrams of its steps.
    fn nodes(&self, cx: &Cx<'_>) -> Result<usize, Error> {
        self.edges.iter().try_fold(0_usize, |sum, edge| {
            Ok(sum.saturating_add(cx.manager.dag_size(&edge.guard)?))
        })
    }
}

/// The states of the layout that satisfy the constraint and the
/// invariants.
fn near(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
    let layout = infer::layout_domain(cx)?;
    let mut states = cx.manager.and(&layout, &cx.model.constraint)?;
    for index in 0..cx.model.properties.len() {
        let next = cx.manager.and(&states, &cx.model.properties[index].1)?;
        if cx.manager.dag_size(&next)? <= DOMAIN_NODES {
            states = next;
        }
    }
    Ok(states)
}

impl<'a, W: Packed> Explicit<'a, W> {
    /// The graph of the states `reached` by a search of `program`, the
    /// lowering of `cx`. Its tables take at most `bytes`.
    ///
    /// # Errors
    ///
    /// A refusal of a reduced or incomplete graph, or a stop.
    ///
    /// ```
    /// # use dive_symbolic::{Error, Row, model::Cx};
    /// # use dive_symbolic::{packed::checked::CheckedProgram, temporal::Explicit};
    /// # fn run(cx: &mut Cx<'_>) -> Result<(), Error> {
    /// let program = CheckedProgram::lower(cx)?;
    /// let (outcome, reached) = program.search_graph(1, 100_000, cx.limits)?;
    /// if let Some(reached) = reached {
    ///     let mut row = outcome.row();
    ///     let mut graph = Explicit::new(cx, &program, reached, 1 << 30)?;
    ///     let properties = cx.model.doc.temporal.clone();
    ///     let violation = graph.check(cx, &mut row, &properties)?;
    /// }
    /// # Ok(())
    /// # }
    /// ```
    pub fn new(
        cx: &mut Cx<'_>,
        program: &'a CheckedProgram<W>,
        reached: Reached<W>,
        bytes: u64,
    ) -> Result<Self, Error> {
        require(
            !cx.model.symmetry && !program.reduced(),
            "temporal properties under symmetry",
        )?;
        let mut room = Room(bytes);
        let graph = Graph::new(reached, &mut room)?;
        cx.limits.check()?;
        let initial = graph.initial(program.program())?;
        let effects: Vec<_> = cx.model.effects.keys().cloned().collect();
        let mut lowering = Lowering::over(program.program(), (NODE_LIMIT, TOO_MANY_NODES))?;
        let actions = effects
            .iter()
            .map(|(guard, effect)| lowering.action(cx.manager, guard, effect))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            program,
            graph,
            initial,
            effects,
            actions,
            room,
        })
    }

    /// Searches the graph for a behavior that violates one of `properties`,
    /// as `--strategy symbolic` does: `row` then reports it, and the trace is
    /// its candidate. The shortest finite prefix that refutes one comes
    /// first, then the first property with an infinite behavior. A row
    /// without a violation names the properties that hold.
    ///
    /// # Errors
    ///
    /// A refusal of an atom, or a stop.
    pub fn check(
        &mut self,
        cx: &mut Cx<'_>,
        row: &mut Row,
        properties: &[Property],
    ) -> Result<Option<Trace>, Error> {
        // An operator undefined in a state an atom is read in refuses the
        // property: the search has already checked the reads it recorded.
        cx.model.deferring = None;
        if let Some(property) = properties.iter().find(|p| p.refuted == Refuted::Always) {
            return self.always(cx, property, row).map(Some);
        }
        let domains = self.domains(cx)?;
        let mut shortest: Option<(&Property, Vec<W>)> = None;
        let mut obligations = Vec::with_capacity(properties.len());
        for property in properties {
            let Refuted::At(ends) = &property.refuted else {
                obligations.push(None);
                continue;
            };
            let obligation = match self.obligation(cx, property, &domains) {
                Ok(obligation) => obligation,
                // Refused below, unless an earlier property has a lasso.
                Err(error) if error.is_unsupported() => {
                    obligations.push(None);
                    continue;
                }
                Err(error) => return Err(error),
            };
            let left = self.room.0;
            let prefix = self.searching(cx, property, &obligation, |search, room| {
                search.prefix(ends, room)
            })?;
            self.room.0 = left;
            if let Some(rows) = prefix
                && shortest
                    .as_ref()
                    .is_none_or(|(_, least)| rows.len() < least.len())
            {
                shortest = Some((property, rows));
            }
            obligations.push(Some(obligation));
        }
        if let Some((property, rows)) = shortest {
            self.count(row, rows.len());
            return self.refuted(cx, property, row, &rows).map(Some);
        }
        for (property, obligation) in properties.iter().zip(obligations) {
            let obligation = match obligation {
                Some(obligation) => obligation,
                None => self.obligation(cx, property, &domains)?,
            };
            let left = self.room.0;
            let word = self.searching(cx, property, &obligation, |search, room| {
                search.violation(room)
            })?;
            self.room.0 = left;
            if let Some(word) = word {
                return self.violated(cx, property, row, &word).map(Some);
            }
        }
        row.insert("temporal_properties", held(properties));
        Ok(None)
    }

    /// `property` lowered over the first of the `domains` that does not refuse
    /// it.
    fn obligation(
        &self,
        cx: &mut Cx<'_>,
        property: &Property,
        (first, second): &(Domain, Option<Domain>),
    ) -> Result<Obligation, Error> {
        match (self.lower(cx, property, first), second) {
            (Err(refusal), Some(exact)) if refusal.is_unsupported() => {
                self.lower(cx, property, exact)
            }
            (lowered, _) => lowered,
        }
    }

    /// Runs `find` on the search of the graph for a violation of `property`.
    fn searching<T>(
        &mut self,
        cx: &Cx<'_>,
        property: &Property,
        obligation: &Obligation,
        find: impl FnOnce(&Search<'_, W>, &mut Room) -> Result<Option<T>, Error>,
    ) -> Result<Option<T>, Error> {
        let moves = Moves::new(self.program.program(), &self.actions);
        let violated = format!("property {}", property.name);
        let search = Search {
            graph: &self.graph,
            moves: &moves,
            initial: &self.initial,
            obligation,
            limits: cx.limits,
            violated: &violated,
            longest: longest(self.room.0, cx.model).min(WORD_LIMIT),
            ticks: Cell::new(0),
        };
        find(&search, &mut self.room)
    }

    /// The states to read an atom over, and those to try after a refusal.
    ///
    /// The steps over every state that satisfies the invariants can need
    /// diagrams far larger than the search itself, and those over a few
    /// thousand scattered states far larger ones than a plain layout.
    fn domains(&self, cx: &mut Cx<'_>) -> Result<(Domain, Option<Domain>), Error> {
        const WHOLE: &str = "a set of states without a limit was left";
        let states = near(cx)?;
        if self.graph.len() > EXACT_STATES {
            let near = self.domain(cx, states, None)?;
            return Ok((near.ok_or_else(|| Error::Bug(WHOLE.to_owned()))?, None));
        }
        let exact = self.exact(cx)?;
        let exact = self.domain(cx, exact, None)?;
        let exact = exact.ok_or_else(|| Error::Bug(WHOLE.to_owned()))?;
        let limit = exact.nodes(cx)?;
        Ok(match self.domain(cx, states, Some(limit))? {
            Some(near) => (near, Some(exact)),
            None => (exact, None),
        })
    }

    /// `states` with the steps from them. `None` when the diagrams of the steps
    /// need more than `limit` nodes, and then it builds no more of them.
    fn domain(
        &self,
        cx: &mut Cx<'_>,
        states: Bdd,
        limit: Option<usize>,
    ) -> Result<Option<Domain>, Error> {
        let mut left = limit;
        let mut fits = |cx: &Cx<'_>, guard: &Bdd| {
            let Some(room) = left else {
                return Ok(true);
            };
            let nodes = cx.manager.dag_size_within(guard, room)?;
            left = nodes.map(|nodes| room - nodes);
            Ok::<_, Error>(nodes.is_some())
        };
        // The step that changes nothing has `states` for its guard, so a large
        // set is left before any step is read.
        if !fits(cx, &states)? {
            return Ok(None);
        }
        let mut edges = Vec::with_capacity(self.effects.len() + 1);
        for (guard, effect) in &self.effects {
            let guard = cx.manager.and(guard, &states)?;
            if !fits(cx, &guard)? {
                return Ok(None);
            }
            edges.push(Edge {
                guard,
                range: None,
                change: effect.to_vec(),
                parts: None,
            });
        }
        edges.push(Edge {
            guard: states.clone(),
            range: None,
            change: Vec::new(),
            parts: None,
        });
        Ok(Some(Domain { states, edges }))
    }

    /// The reached states.
    fn exact(&self, cx: &mut Cx<'_>) -> Result<Bdd, Error> {
        let rows = (0..self.graph.len())
            .map(|state| self.graph.row(state))
            .collect::<Result<Vec<_>, _>>()?;
        let bits: Vec<Bit> = self.program.bits().to_vec();
        union(cx, &bits, bits.len(), &rows)
    }

    fn lower(
        &self,
        cx: &mut Cx<'_>,
        property: &Property,
        domain: &Domain,
    ) -> Result<Obligation, Error> {
        let atoms = atoms(cx, property, &domain.states, &domain.edges)?;
        let mut predicates = Predicates {
            lowering: Lowering::over(self.program.program(), (NODE_LIMIT, TOO_MANY_NODES))?,
            dag: Dag::default(),
            memo: OrderedMap::new(),
            domain,
            atoms: &atoms,
        };
        let components = property
            .components
            .iter()
            .map(|component| predicates.component(cx, component))
            .collect::<Result<_, _>>()?;
        let pairs = property
            .pairs
            .iter()
            .map(|(persistent, recurring)| {
                Ok((
                    predicates.per_move(cx, &[persistent])?,
                    predicates.per_move(cx, &[recurring])?,
                ))
            })
            .collect::<Result<_, Error>>()?;
        Ok(Obligation {
            dag: predicates.dag,
            components,
            pairs,
        })
    }

    fn trace(&self, cx: &mut Cx<'_>, rows: &[W], ending: Ending) -> Result<Trace, Error> {
        let states = rows
            .iter()
            .map(|&row| self.program.decode(cx, row))
            .collect::<Result<_, _>>()?;
        Ok(Trace {
            variables: cx.model.names.clone(),
            states,
            ending,
        })
    }

    fn violated(
        &self,
        cx: &mut Cx<'_>,
        property: &Property,
        row: &mut Row,
        word: &Word<W>,
    ) -> Result<Trace, Error> {
        let ending = cycle_ending(&Lasso {
            property: property.name.clone(),
            states: Vec::new(),
            back_to: word.back_to,
            stuttering: word.stuttering,
        });
        row.insert("verdict", ending.verdict())
            .insert("ending", ending.to_json());
        self.trace(cx, &word.rows, ending)
    }

    fn refuted(
        &self,
        cx: &mut Cx<'_>,
        property: &Property,
        row: &mut Row,
        rows: &[W],
    ) -> Result<Trace, Error> {
        let ending = Ending::BadPrefix {
            name: property.name.clone(),
        };
        row.insert("verdict", ending.verdict())
            .insert("ending", ending.to_json());
        self.trace(cx, rows, ending)
    }

    /// Puts in `row` the counts of the search that has expanded every state
    /// of the first `expanded` layers: where TLC stops.
    fn count(&self, row: &mut Row, expanded: usize) {
        let seen = self.graph.layers.iter().take(expanded + 1);
        let distinct: u64 = seen.clone().map(|layer| layer.distinct).sum();
        let generated: u128 = seen.clone().map(|layer| layer.generated).sum();
        let depth = seen.filter(|layer| layer.distinct > 0).count();
        row.insert("distinct", distinct)
            .insert("generated", u64::try_from(generated).unwrap_or(u64::MAX))
            .insert("depth", depth);
    }

    /// The finite trace of a property that is false of every behavior: TLC
    /// stops once it has expanded one initial state. The strategy asks
    /// [`decided`](super::decided) before it searches; this is for a model
    /// that leaves the question to the search.
    fn always(&self, cx: &mut Cx<'_>, property: &Property, row: &mut Row) -> Result<Trace, Error> {
        let missing = || Error::Bug("no initial state to refute a property".to_owned());
        let program = self.program.program();
        let initial = cx.manager.and(&cx.model.initial, &cx.model.constraint)?;
        // The state the symbolic search takes.
        let bits: Vec<Bit> = cx.model.variables().collect();
        let point = cx.manager.pick(&initial, &bits)?.ok_or_else(missing)?;
        let mut state = W::default();
        for (position, bit) in (0_u32..).zip(&program.bits) {
            if bits.iter().zip(&point).any(|(at, set)| at == bit && *set) {
                state |= W::bit(position);
            }
        }
        let mut seen: HashSet<W> = program
            .initials
            .iter()
            .copied()
            .filter(|&row| program.admits(row))
            .collect();
        let initially = seen.len();
        let mut generated = u128::from(program.initial_generated);
        for (at, action) in program.actions.iter().enumerate() {
            if let Some(next) = action.successor(state, program.word) {
                generated += u128::from(self.program.weight(at));
                if program.admits(next) {
                    seen.insert(next);
                }
            }
        }
        row.insert("distinct", seen.len())
            .insert("generated", u64::try_from(generated).unwrap_or(u64::MAX))
            .insert("depth", if seen.len() == initially { 1_u64 } else { 2 });
        self.refuted(cx, property, row, &[state])
    }
}

/// The set of `rows`, which agree above the lowest `free` positions.
fn union<W: Packed>(cx: &mut Cx<'_>, bits: &[Bit], free: usize, rows: &[W]) -> Result<Bdd, Error> {
    if rows.is_empty() {
        return Ok(cx.manager.constant(false));
    }
    let Some(position) = free.checked_sub(1) else {
        return Ok(cx.manager.constant(true));
    };
    // The numbers of the graph ascend with their rows.
    let at = u32::try_from(position).map_err(|_| Error::Bug("a packed position".to_owned()))?;
    let split = rows.partition_point(|row| !row.has(at));
    let (low, high) = rows.split_at(split);
    let low = union(cx, bits, position, low)?;
    let high = union(cx, bits, position, high)?;
    let bit = cx.manager.current(bits[position])?;
    cx.manager.ite(&bit, &high, &low)
}

/// The predicates of one property as they are lowered to one diagram.
struct Predicates<'a> {
    lowering: Lowering,
    dag: Dag,
    memo: OrderedMap<Bdd, u32>,
    domain: &'a Domain,
    atoms: &'a [Truth],
}

impl Predicates<'_> {
    /// `f`, or a constant that equals it on every row of `care`.
    fn root(&mut self, cx: &mut Cx<'_>, f: &Bdd, care: &Bdd) -> Result<Root, Error> {
        let both = cx.manager.and(f, care)?;
        if cx.manager.is_false(&both) {
            return Ok(Root::Const(false));
        }
        if both == *care {
            return Ok(Root::Const(true));
        }
        self.lowering
            .edge(cx.manager, f, &mut self.memo, &mut self.dag)
    }

    /// The conjunction of `conditions` on each move.
    fn per_move(&mut self, cx: &mut Cx<'_>, conditions: &[&Cond]) -> Result<Vec<Root>, Error> {
        let domain = self.domain;
        let mut roots = Vec::with_capacity(domain.edges.len());
        for (at, edge) in domain.edges.iter().enumerate() {
            cx.limits.check()?;
            let mut holds = cx.manager.constant(true);
            for &term in conditions {
                let term = condition(cx, term, self.atoms, at)?;
                holds = cx.manager.and(&holds, &term)?;
            }
            roots.push(self.root(cx, &holds, &edge.guard)?);
        }
        Ok(roots)
    }

    /// The conjunction of the literals `chosen`, on move `at`.
    fn literals(&self, cx: &mut Cx<'_>, chosen: &[(usize, bool)], at: usize) -> Result<Bdd, Error> {
        let mut holds = cx.manager.constant(true);
        for &(atom, positive) in chosen {
            let truth = self.atoms[atom].on(at).clone();
            let truth = if positive {
                truth
            } else {
                cx.manager.not(&truth)?
            };
            holds = cx.manager.and(&holds, &truth)?;
        }
        Ok(holds)
    }

    fn component(
        &mut self,
        cx: &mut Cx<'_>,
        component: &Component,
    ) -> Result<cycle::Component, Error> {
        let domain = self.domain;
        let small = |node: &usize| {
            u16::try_from(*node)
                .map_err(|_| Error::refusal("a temporal tableau of more than 65535 nodes"))
        };
        let mut nodes = Vec::with_capacity(component.nodes.len());
        for node in &component.nodes {
            cx.limits.check()?;
            let (states, steps): (Vec<_>, Vec<_>) = node
                .literals
                .iter()
                .partition(|(atom, _)| matches!(self.atoms[*atom], Truth::State(_)));
            let holds = self.literals(cx, &states, 0)?;
            let holds = self.root(cx, &holds, &domain.states)?;
            let mut per_move = Vec::with_capacity(domain.edges.len());
            for (at, edge) in domain.edges.iter().enumerate() {
                let taken = self.literals(cx, &steps, at)?;
                per_move.push(self.root(cx, &taken, &edge.guard)?);
            }
            let successors: BTreeSet<usize> = node.successors.iter().copied().collect();
            nodes.push(cycle::Node {
                holds,
                steps: per_move,
                successors: successors.iter().map(small).collect::<Result<_, _>>()?,
                fulfilled: node.fulfilled.clone(),
            });
        }
        let mut alternatives = Vec::with_capacity(component.alternatives.len());
        for alternative in &component.alternatives {
            let always: Vec<&Cond> = alternative.always.iter().collect();
            alternatives.push(cycle::Fairness {
                always: self.per_move(cx, &always)?,
                recurring: alternative
                    .recurring
                    .iter()
                    .map(|condition| self.per_move(cx, &[condition]))
                    .collect::<Result<_, _>>()?,
            });
        }
        Ok(cycle::Component {
            nodes,
            roots: component
                .roots
                .iter()
                .map(small)
                .collect::<Result<_, _>>()?,
            promises: component.promises,
            alternatives,
        })
    }
}
