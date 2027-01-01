//! Temporal properties on sampled traces (ADR 0162 §4).
//!
//! Each trace `s0 .. sn` defines a trace graph `G`: its nodes are the
//! trace's distinct states under exact value equality, its edges the sampled
//! steps, and every node has a stuttering self-loop. Every infinite path of
//! `G` from `s0` is a behavior of `Init /\ [][Next]_vars`. A violation of a
//! property `p` is a path on which every fairness conjunct holds and `p` is
//! false; this module finds one by searching `G` times an automaton for
//! `Fair /\ ~p`.
//!
//! The formula `Fair /\ ~p` comes from `dive_liveness::plan::lower_violation`.
//! Its negation-normal form is split into acceptance clauses (disjunctions
//! of `[]<>B` and `<>[]B` with `B` free of temporal operators, as `WF` and
//! `SF` lower) and a residual compiled to a generalized Büchi tableau
//! (`dive_liveness::formula::compile`). A strongly connected part of the
//! product accepts when it fulfils every tableau promise and every clause:
//! a `[]<>B` term by an edge where `B` holds, a `<>[]B` term by restricting
//! the part to edges where `B` holds and searching again (an Emerson-Lei
//! check). Conditions read a state predicate on an edge's source and an
//! action predicate on the edge.
//!
//! A found word is compressed (consecutive equal states removed; every TLA+
//! formula is invariant under stuttering), its complete set of false
//! configured properties is computed with `Formula::evaluate_word`, and the
//! caller validates it independently with `dive-trace` before reporting it.
//! Nothing here reports that a property holds: a trace on which no violation
//! was found either contributed a fair behavior (`checked`) or did not.

use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;

use dive_core::Handle;
use dive_eval::next::StateVals;
use dive_eval::{ErrorClass, EvalError, St};
use dive_liveness::analyze::AnalysisError;
use dive_liveness::formula::{
    Atom, AtomKind, Formula, Limits, Literal, Node, Tableau, TableauNode, compile,
};
use dive_liveness::plan::{AtomTest, Plan, PredicateAtom, lower_violation};
use dive_model::Model;
use dive_runtime::budget::{Budget, EvaluationControl, Phase};
use dive_sim::{Answer, Outcome, TemporalEnding, Unchecked, Unevaluated};

use crate::core_native_atoms::NativeAtoms;

/// Work units charged for one `ENABLED` evaluation: a successor search.
const ENABLED_COST: u64 = 16;

/// Word cells `Formula::evaluate_word` may fill for one claim.
const WORD_CELLS: usize = 64 * 1024 * 1024;

/// A configured property, planned once per run.
struct Claim {
    name: String,
    plan: Plan,
    /// `Fair /\ ~p`.
    violation: Compiled,
    /// `p` alone over the plan's nodes, for the false-property set of a word.
    property: Formula,
    /// Atoms `property` reads.
    property_atoms: Vec<usize>,
    /// `p` in negation-normal form, for finite refutation.
    positive: (Arena, usize),
    /// The atoms TLC's simulator reads ahead of its search: those under a
    /// `[]<>` or `<>[]` of `violation`, which include fairness. The flag says
    /// whether one stands only under `[]<>`.
    recurring: Vec<(Atom, bool)>,
}

/// The per-run temporal checker. Shared by every worker; a trace's check
/// reads only the trace, so its result is a function of the trace.
pub(crate) struct Checker {
    claims: Vec<Claim>,
    /// `Fair` alone, over the first claim's atoms.
    fair: Compiled,
    /// Leading atoms of every claim's plan that are its fairness atoms,
    /// identical across claims and therefore evaluated once.
    shared_atoms: usize,
    bad_prefix: bool,
    budget: Option<u64>,
}

/// A per-trace verdict.
pub(crate) enum Verdict {
    /// A counterexample word, not yet independently validated.
    Violation(Word),
    /// For each claim, `None` when checked, else why not.
    Coverage(Vec<Option<Unchecked>>),
}

/// A counterexample: states in order, the action into each next state (for a
/// lasso, also the one that closes the loop), how
/// the word continues, and the configured properties false on it.
#[derive(Clone)]
pub(crate) struct Word {
    pub(crate) states: Vec<StateVals>,
    pub(crate) actions: Vec<usize>,
    pub(crate) ending: TemporalEnding,
    pub(crate) properties: Vec<String>,
    /// Other properties with a part that has no value.
    pub(crate) unevaluated: Vec<Unevaluated>,
}

/// Why a check stopped without a verdict for the trace.
enum Stop {
    Budget,
    /// A part of a property has no value.
    Unread(Box<EvalError>),
    Failed(Outcome),
}

impl Stop {
    /// What the stop makes of the run; `None` for the trace's own budget.
    fn outcome(self) -> Option<Outcome> {
        match self {
            Self::Budget => None,
            Self::Unread(error) => Some(Outcome::Unsupported(format!(
                "simulation temporal predicate evaluation: {}",
                error.message()
            ))),
            Self::Failed(outcome) => Some(outcome),
        }
    }
}

/// The properties that the check of one trace could not evaluate, by claim,
/// each with its first error, in the order met.
type Open = Vec<(usize, Box<EvalError>)>;

impl Checker {
    /// Plans every configured property. A planning refusal is a named
    /// refusal of the run; no state has been generated yet.
    pub(crate) fn new(
        model: &Model,
        bad_prefix: bool,
        budget: Option<u64>,
    ) -> Result<Option<Self>, Outcome> {
        if model.implied_temporals.is_empty() {
            return Ok(None);
        }
        let refused = |name: &str, detail: String| {
            Outcome::Unsupported(format!("simulation temporal property {name}: {detail}"))
        };
        let mut claims = Vec::new();
        let mut fair = None;
        for named in model.property_claims() {
            let plan = lower_violation(model, &named.pred, Limits::default())
                .map_err(|error| refused(&named.name, error.to_string()))?;
            let nodes = plan.formula.nodes();
            let Some(Node::And(conjuncts)) = nodes.get(plan.formula.root()) else {
                return Err(Outcome::Internal(
                    "simulation temporal plan is not a conjunction".into(),
                ));
            };
            let Some((&negated, fairness)) = conjuncts.split_last() else {
                return Err(Outcome::Internal(
                    "simulation temporal plan has no property".into(),
                ));
            };
            let Some(&Node::Not(property)) = nodes.get(negated) else {
                return Err(Outcome::Internal(
                    "simulation temporal plan does not negate its property".into(),
                ));
            };
            let mut arena = Arena::default();
            let root = arena.nnf(nodes, plan.formula.root(), true);
            let recurring = arena.recurring(root);
            let violation =
                Compiled::new(&arena, root).map_err(|detail| refused(&named.name, detail))?;
            if fair.is_none() {
                let mut arena = Arena::default();
                let parts: Vec<usize> = fairness
                    .iter()
                    .map(|&c| arena.nnf(nodes, c, true))
                    .collect();
                let root = arena.and(parts);
                fair = Some(
                    Compiled::new(&arena, root).map_err(|detail| refused(&named.name, detail))?,
                );
            }
            let property_formula = Formula::new(nodes.to_vec(), property)
                .map_err(|error| refused(&named.name, error.to_string()))?;
            let property_atoms = reachable_atoms(nodes, property);
            let mut positive = Arena::default();
            let top = positive.nnf(nodes, property, true);
            claims.push(Claim {
                name: named.name.clone(),
                plan,
                violation,
                property: property_formula,
                property_atoms,
                positive: (positive, top),
                recurring,
            });
        }
        let Some(fair) = fair else {
            return Ok(None);
        };
        // Fairness is lowered first, in the same order, for every claim.
        let shared_atoms = claims.first().map_or(0, |first| {
            let fairness = fairness_atoms(&first.plan);
            if claims.iter().all(|claim| {
                fairness_atoms(&claim.plan) == fairness
                    && claim.plan.atoms[..fairness]
                        .iter()
                        .zip(&first.plan.atoms[..fairness])
                        .all(|(a, b)| {
                            a.pred.expr == b.pred.expr && a.kind == b.kind && a.test == b.test
                        })
            }) {
                fairness
            } else {
                0
            }
        });
        Ok(Some(Self {
            claims,
            fair,
            shared_atoms,
            bad_prefix,
            budget,
        }))
    }

    /// The atoms a check evaluates: every claim's own atoms, and the shared
    /// fairness atoms once, from the first claim.
    fn evaluated_atoms(&self) -> impl Iterator<Item = &PredicateAtom> {
        self.claims.iter().enumerate().flat_map(|(index, claim)| {
            let from = if index == 0 { 0 } else { self.shared_atoms };
            claim.plan.atoms.iter().skip(from)
        })
    }

    /// One worker's native evaluator for this checker's atoms on Core's
    /// compiled machine over `store`. An atom Core does not compile, and
    /// every native fallback, stays with the dive-eval evaluator; `None`
    /// leaves every atom there.
    pub(crate) fn native(
        &self,
        model: &Model,
        store: &Arc<dive_core::Store>,
        budget: &Budget,
        opts: dive_core::Opts,
    ) -> Option<NativeTemporal> {
        let control = EvaluationControl::new(budget, Phase::Simulation).ok()?;
        let atoms =
            NativeAtoms::prepare_atoms(model, store, self.evaluated_atoms(), &control, opts)
                .ok()?;
        Some(NativeTemporal {
            atoms,
            control,
            ids: WordMap::default(),
            truths: WordMap::default(),
            pure: WordMap::default(),
        })
    }

    /// Configured property names, in order.
    pub(crate) fn names(&self) -> impl Iterator<Item = &str> {
        self.claims.iter().map(|claim| claim.name.as_str())
    }

    /// Checks one trace. `truncated` says the trace was cut by the depth
    /// (it neither closed nor terminated); `actions[k]` led from trace state
    /// `k` to `k + 1`.
    pub(crate) fn check(
        &self,
        model: &Model,
        native: Option<&mut NativeTemporal>,
        graph: &TraceGraph,
        actions: &[usize],
        truncated: bool,
    ) -> Result<Verdict, Outcome> {
        let budget = self
            .budget
            .unwrap_or_else(|| dive_sim::liveness_budget(graph.path.len()));
        let mut native = native;
        let ids = native
            .as_deref_mut()
            .map(|native| native.node_ids(graph))
            .unwrap_or_default();
        let mut cx = Cx {
            model,
            checker: self,
            native,
            ids,
            graph,
            state: WordMap::default(),
            action: WordMap::default(),
            work: 0,
            budget,
        };
        let over = || Verdict::Coverage(vec![Some(Unchecked::Budget); self.claims.len()]);
        match cx.run(actions) {
            // The word violates the property whatever is left unread.
            Ok(Some(word)) => Ok(Verdict::Violation(word)),
            Ok(None) => {
                let fair = match cx.search(&self.fair, None, false) {
                    Ok(found) => found.is_some(),
                    Err(stop) => return stop.outcome().map_or_else(|| Ok(over()), Err),
                };
                let read = match cx.read_recurring() {
                    Ok(()) => true,
                    Err(stop) => match stop.outcome() {
                        None => false,
                        Some(outcome) => return Err(outcome),
                    },
                };
                let reason = if !read {
                    Some(Unchecked::Budget)
                } else if fair {
                    None
                } else if truncated {
                    Some(Unchecked::Truncated)
                } else {
                    Some(Unchecked::NoFairBehavior)
                };
                Ok(Verdict::Coverage(vec![reason; self.claims.len()]))
            }
            Err(stop) => stop.outcome().map_or_else(|| Ok(over()), Err),
        }
    }
}

/// Atoms at the start of a plan that its fairness conjuncts own: those the
/// conjuncts before the negated property read.
fn fairness_atoms(plan: &Plan) -> usize {
    let nodes = plan.formula.nodes();
    let Some(Node::And(conjuncts)) = nodes.get(plan.formula.root()) else {
        return 0;
    };
    let Some((_, fairness)) = conjuncts.split_last() else {
        return 0;
    };
    fairness
        .iter()
        .flat_map(|&c| reachable_atoms(nodes, c))
        .max()
        .map_or(0, |max| max + 1)
}

/// The atom indices a node reads, sorted.
fn reachable_atoms(nodes: &[Node], root: usize) -> Vec<usize> {
    let mut seen = vec![false; nodes.len()];
    let mut stack = vec![root];
    let mut atoms = Vec::new();
    while let Some(n) = stack.pop() {
        if std::mem::replace(&mut seen[n], true) {
            continue;
        }
        match &nodes[n] {
            Node::Bool(_) => {}
            Node::Atom(atom) => atoms.push(atom.index),
            Node::Not(c) | Node::Always(c) | Node::Eventually(c) => stack.push(*c),
            Node::And(cs) | Node::Or(cs) => stack.extend(cs.iter().copied()),
        }
    }
    atoms.sort_unstable();
    atoms.dedup();
    atoms
}

/// A formula in negation-normal form, hash-consed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum F {
    Bool(bool),
    Lit(Atom, bool),
    And(Vec<usize>),
    Or(Vec<usize>),
    Always(usize),
    Eventually(usize),
}

#[derive(Default)]
struct Arena {
    nodes: Vec<F>,
    interned: HashMap<F, usize>,
    converted: HashMap<(usize, bool), usize>,
}

impl Arena {
    fn intern(&mut self, f: F) -> usize {
        if let Some(&id) = self.interned.get(&f) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(f.clone());
        self.interned.insert(f, id);
        id
    }

    fn junction(&mut self, conjunction: bool, items: Vec<usize>) -> usize {
        let mut flat = Vec::new();
        for item in items {
            match &self.nodes[item] {
                F::Bool(b) if *b == conjunction => {}
                F::Bool(_) => return self.intern(F::Bool(!conjunction)),
                F::And(cs) if conjunction => flat.extend(cs.iter().copied()),
                F::Or(cs) if !conjunction => flat.extend(cs.iter().copied()),
                _ => flat.push(item),
            }
        }
        let mut seen = std::collections::HashSet::new();
        flat.retain(|item| seen.insert(*item));
        match flat.len() {
            0 => self.intern(F::Bool(conjunction)),
            1 => flat[0],
            _ if conjunction => self.intern(F::And(flat)),
            _ => self.intern(F::Or(flat)),
        }
    }

    fn and(&mut self, items: Vec<usize>) -> usize {
        self.junction(true, items)
    }

    /// The negation-normal form of `node` (negated unless `positive`).
    fn nnf(&mut self, nodes: &[Node], node: usize, positive: bool) -> usize {
        if let Some(&id) = self.converted.get(&(node, positive)) {
            return id;
        }
        let id = match &nodes[node] {
            Node::Bool(b) => self.intern(F::Bool(*b == positive)),
            Node::Atom(atom) => self.intern(F::Lit(*atom, positive)),
            Node::Not(c) => self.nnf(nodes, *c, !positive),
            Node::And(cs) | Node::Or(cs) => {
                let conjunction = matches!(nodes[node], Node::And(_)) == positive;
                let items = cs.iter().map(|&c| self.nnf(nodes, c, positive)).collect();
                self.junction(conjunction, items)
            }
            Node::Always(c) | Node::Eventually(c) => {
                let always = matches!(nodes[node], Node::Always(_)) == positive;
                let child = self.nnf(nodes, *c, positive);
                match self.nodes[child] {
                    F::Bool(_) => child,
                    _ if always => self.intern(F::Always(child)),
                    _ => self.intern(F::Eventually(child)),
                }
            }
        };
        self.converted.insert((node, positive), id);
        id
    }

    fn temporal(&self, f: usize) -> bool {
        match &self.nodes[f] {
            F::Bool(_) | F::Lit(..) => false,
            F::Always(_) | F::Eventually(_) => true,
            F::And(cs) | F::Or(cs) => cs.iter().any(|&c| self.temporal(c)),
        }
    }

    /// `[]<>B` (`Some((true, B))`) or `<>[]B` (`Some((false, B))`), `B`
    /// free of temporal operators.
    fn acceptance_term(&self, f: usize) -> Option<(bool, usize)> {
        let (outer, recur) = match self.nodes[f] {
            F::Always(c) => (c, true),
            F::Eventually(c) => (c, false),
            _ => return None,
        };
        let inner = match (recur, &self.nodes[outer]) {
            (true, F::Eventually(b)) | (false, F::Always(b)) => *b,
            _ => return None,
        };
        (!self.temporal(inner)).then_some((recur, inner))
    }

    /// The atoms under the acceptance terms that `root` combines, sorted,
    /// each with whether all its terms are `[]<>`. A `[]<>` below another
    /// temporal operator is part of TLC's tableau, which reads its predicates
    /// only where they are asked for.
    fn recurring(&self, root: usize) -> Vec<(Atom, bool)> {
        let mut atoms = BTreeMap::new();
        // Each node with the kind of the acceptance term it is inside.
        let mut stack = vec![(root, None)];
        while let Some((f, term)) = stack.pop() {
            match (&self.nodes[f], term) {
                (F::Lit(atom, _), Some(recur)) => {
                    *atoms.entry(*atom).or_insert(true) &= recur;
                }
                (F::And(cs) | F::Or(cs), _) => stack.extend(cs.iter().map(|&c| (c, term))),
                _ => stack.extend(
                    self.acceptance_term(f)
                        .map(|(recur, body)| (body, Some(recur))),
                ),
            }
        }
        atoms.into_iter().collect()
    }
}

/// One disjunct of an acceptance clause: `[]<>cond` when `recur`, else
/// `<>[]cond`.
#[derive(Clone, Copy)]
struct Term {
    recur: bool,
    cond: usize,
}

/// An automaton for a formula: acceptance clauses plus a tableau for the
/// rest. Conditions are nodes of `arena`.
struct Compiled {
    arena: Vec<F>,
    clauses: Vec<Vec<Term>>,
    tableau: Tableau,
}

impl Compiled {
    fn new(arena: &Arena, root: usize) -> Result<Self, String> {
        let conjuncts = match &arena.nodes[root] {
            F::And(cs) => cs.clone(),
            _ => vec![root],
        };
        let mut clauses = Vec::new();
        let mut residual = Vec::new();
        for conjunct in conjuncts {
            let disjuncts = match &arena.nodes[conjunct] {
                F::Or(cs) => cs.clone(),
                _ => vec![conjunct],
            };
            let terms: Option<Vec<Term>> = disjuncts
                .iter()
                .map(|&d| {
                    arena
                        .acceptance_term(d)
                        .map(|(recur, cond)| Term { recur, cond })
                })
                .collect();
            match terms {
                Some(terms) => clauses.push(terms),
                None => residual.push(conjunct),
            }
        }
        let tableau = if residual.is_empty() {
            Tableau {
                nodes: vec![TableauNode {
                    literals: Vec::new(),
                    successors: vec![0],
                    fulfilled: Vec::new(),
                }],
                roots: vec![0],
                promise_count: 0,
            }
        } else {
            let mut nodes = Vec::new();
            let mut exported = HashMap::new();
            let parts: Vec<usize> = residual
                .iter()
                .map(|&r| export(arena, r, &mut nodes, &mut exported))
                .collect();
            let root = if parts.len() == 1 {
                parts[0]
            } else {
                nodes.push(Node::And(parts));
                nodes.len() - 1
            };
            let formula = Formula::new(nodes, root).map_err(|e| e.to_string())?;
            compile(&formula, Limits::default()).map_err(|e| e.to_string())?
        };
        Ok(Self {
            arena: arena.nodes.clone(),
            clauses,
            tableau,
        })
    }
}

/// Writes an arena node as liveness formula nodes, children first.
fn export(
    arena: &Arena,
    f: usize,
    nodes: &mut Vec<Node>,
    exported: &mut HashMap<usize, usize>,
) -> usize {
    if let Some(&id) = exported.get(&f) {
        return id;
    }
    let node = match &arena.nodes[f] {
        F::Bool(b) => Node::Bool(*b),
        F::Lit(atom, true) => Node::Atom(*atom),
        F::Lit(atom, false) => {
            nodes.push(Node::Atom(*atom));
            Node::Not(nodes.len() - 1)
        }
        F::And(cs) => Node::And(
            cs.iter()
                .map(|&c| export(arena, c, nodes, exported))
                .collect(),
        ),
        F::Or(cs) => Node::Or(
            cs.iter()
                .map(|&c| export(arena, c, nodes, exported))
                .collect(),
        ),
        F::Always(c) => Node::Always(export(arena, *c, nodes, exported)),
        F::Eventually(c) => Node::Eventually(export(arena, *c, nodes, exported)),
    };
    nodes.push(node);
    let id = nodes.len() - 1;
    exported.insert(f, id);
    id
}

/// A trace graph: distinct states under exact equality, sampled steps and
/// a stuttering self-loop at every node.
#[derive(Default)]
pub(crate) struct TraceGraph {
    states: Vec<StateVals>,
    /// Each node's interned Core row, for native atom evaluation.
    rows: Vec<Vec<Handle>>,
    buckets: WordMap<u64, Vec<usize>>,
    /// `(from, to, action)`; a self-loop has no action.
    edges: Vec<(usize, usize, Option<usize>)>,
    edge_index: WordMap<(usize, usize), usize>,
    out: Vec<Vec<usize>>,
    /// The node of each trace position.
    path: Vec<usize>,
    /// The trace position whose step first reached an earlier state.
    closed_at: Option<usize>,
}

impl TraceGraph {
    /// Appends the next trace state, reached by `action` from the previous
    /// one, with its interned Core row. True when this step reached a state
    /// already in the trace.
    ///
    /// # Errors
    /// An incomparable value.
    pub(crate) fn push(
        &mut self,
        model: &Model,
        state: StateVals,
        row: &[Handle],
        action: Option<usize>,
    ) -> Result<bool, String> {
        let mut hasher = WordHasher::default();
        state.hash(&mut hasher);
        let key = hasher.finish();
        let mut found = None;
        for &candidate in self.buckets.get(&key).into_iter().flatten() {
            if same(model, &self.states[candidate], &state)? {
                found = Some(candidate);
                break;
            }
        }
        let node = if let Some(node) = found {
            node
        } else {
            let node = self.states.len();
            self.states.push(state);
            self.rows.push(row.to_vec());
            self.out.push(Vec::new());
            self.buckets.entry(key).or_default().push(node);
            self.edge(node, node, None);
            node
        };
        let closed = found.is_some() && !self.path.is_empty();
        if let Some(&previous) = self.path.last() {
            self.edge(previous, node, action);
        }
        if closed && self.closed_at.is_none() {
            self.closed_at = Some(self.path.len());
        }
        self.path.push(node);
        Ok(closed)
    }

    fn edge(&mut self, from: usize, to: usize, action: Option<usize>) {
        if self.edge_index.contains_key(&(from, to)) {
            return;
        }
        let id = self.edges.len();
        self.edges.push((from, to, action));
        self.edge_index.insert((from, to), id);
        self.out[from].push(id);
    }

    /// The trace position of the step that first closed a loop, if any.
    pub(crate) const fn closed_at(&self) -> Option<usize> {
        self.closed_at
    }
}

fn same(model: &Model, a: &StateVals, b: &StateVals) -> Result<bool, String> {
    if a.len() != b.len() {
        return Ok(false);
    }
    for (left, right) in a.iter().zip(b.iter()) {
        match (left, right) {
            (Some(left), Some(right)) => {
                if !model
                    .evaluator
                    .equal_values(left, right)
                    .map_err(|error| format!("simulation trace state equality: {error}"))?
                {
                    return Ok(false);
                }
            }
            (None, None) => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// A product node: trace-graph node and tableau node.
type Pn = (usize, usize);

/// A product graph, built breadth-first from its initial nodes.
struct Product {
    nodes: Vec<Pn>,
    /// `(from, to, trace-graph edge)`.
    edges: Vec<(usize, usize, usize)>,
    out: Vec<Vec<usize>>,
    initial: Vec<usize>,
}

/// An accepting part of a product: its edges and the waypoints a cycle
/// through it must visit.
struct Accepting {
    allowed: Vec<bool>,
    nodes: Vec<usize>,
    waypoints: Vec<Waypoint>,
}

#[derive(Clone, Copy)]
enum Waypoint {
    Node(usize),
    Edge(usize),
}

/// One trace's check: cached atom values and the work spent.
struct Cx<'a> {
    model: &'a Model,
    checker: &'a Checker,
    native: Option<&'a mut NativeTemporal>,
    /// The worker-wide row id of each trace-graph node, with `native`.
    ids: Vec<u32>,
    graph: &'a TraceGraph,
    /// `(owner, atom, node)`.
    state: WordMap<(usize, usize, usize), bool>,
    /// `(owner, atom, edge)`.
    action: WordMap<(usize, usize, usize), bool>,
    work: u64,
    budget: u64,
}

impl Cx<'_> {
    fn charge(&mut self, units: u64) -> Result<(), Stop> {
        self.work = self.work.saturating_add(units);
        if self.work > self.budget {
            Err(Stop::Budget)
        } else {
            Ok(())
        }
    }

    /// The counterexample of the trace, if it has one. In the default
    /// profile, a property that cannot be evaluated does not hide one of
    /// another property; without one, its error ends the run, also when the
    /// budget ended the rest of the search.
    fn run(&mut self, actions: &[usize]) -> Result<Option<Word>, Stop> {
        let mut open = Open::new();
        let found = self.find(actions, &mut open);
        match (found, open.into_iter().next()) {
            (Ok(None) | Err(Stop::Budget), Some((_, error))) => Err(Stop::Unread(error)),
            (found, _) => found,
        }
    }

    /// `found`, or nothing where claim `index` has no value, which `open`
    /// then lists. TLC's profile ends the run there.
    fn unless_unread<T>(
        &self,
        index: usize,
        found: Result<Option<T>, Stop>,
        open: &mut Open,
    ) -> Result<Option<T>, Stop> {
        match found {
            Err(Stop::Unread(error)) if self.checker.bad_prefix => {
                if open.iter().all(|(claim, _)| *claim != index) {
                    open.push((index, error));
                }
                Ok(None)
            }
            found => found,
        }
    }

    /// Claims are searched in configuration order; the first word found is
    /// the counterexample. Then, in the default profile, finite refutations.
    fn find(&mut self, actions: &[usize], open: &mut Open) -> Result<Option<Word>, Stop> {
        let checker = self.checker;
        for (index, claim) in checker.claims.iter().enumerate() {
            let found = self.search(&claim.violation, Some(index), true);
            if let Some((sequence, back)) = self.unless_unread(index, found, open)? {
                let word = self.word(&sequence, back, index, open).map(Some);
                if let Some(word) = self.unless_unread(index, word, open)? {
                    return Ok(Some(word));
                }
            }
        }
        if checker.bad_prefix {
            for (index, claim) in checker.claims.iter().enumerate() {
                let found = self.refutation(index);
                if let Some(length) = self.unless_unread(index, found, open)? {
                    return Ok(Some(Word {
                        states: self.graph.path[..length]
                            .iter()
                            .map(|&n| self.graph.states[n].clone())
                            .collect(),
                        actions: actions[..length - 1].to_vec(),
                        ending: TemporalEnding::BadPrefix(claim.name.clone()),
                        properties: Vec::new(),
                        unevaluated: self.unevaluated(&[], std::slice::from_ref(&claim.name), open),
                    }));
                }
            }
        }
        Ok(None)
    }

    /// Reads the recurring atoms on the trace's states and steps, as TLC
    /// does, so that one without a value ends the run also where the search
    /// did not ask for it. TLC reads a state predicate under `[]<>` only on
    /// the first state and where a step reaches a new state. The reading may
    /// spend as much as the search.
    fn read_recurring(&mut self) -> Result<(), Stop> {
        self.work = 0;
        let (checker, graph) = (self.checker, self.graph);
        let mut leads = vec![false; graph.states.len()];
        leads[graph.path[0]] = true;
        let mut reached = leads.clone();
        for step in graph.path.windows(2) {
            leads[step[0]] |= !std::mem::replace(&mut reached[step[1]], true);
        }
        for (index, claim) in checker.claims.iter().enumerate() {
            for &(atom, recur) in &claim.recurring {
                if index > 0 && atom.index < checker.shared_atoms {
                    continue;
                }
                for (node, &leads) in leads.iter().enumerate() {
                    if atom.kind == AtomKind::Action {
                        for &edge in &graph.out[node] {
                            self.atom(Some(index), atom, edge, true)?;
                        }
                    } else if leads || !recur {
                        self.atom(Some(index), atom, self.self_loop(node), true)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The owner of `atom` in claim `claim`'s plan (`None`: the fairness
    /// automaton, over the first claim's atoms).
    fn owner(&self, claim: Option<usize>, atom: usize) -> (usize, usize) {
        match claim {
            Some(index) if atom >= self.checker.shared_atoms => (index + 1, index),
            Some(_) | None => (0, 0),
        }
    }

    fn atom(
        &mut self,
        claim: Option<usize>,
        atom: Atom,
        edge: usize,
        expensive: bool,
    ) -> Result<Option<bool>, Stop> {
        let (owner, plan) = self.owner(claim, atom.index);
        let (from, to, _) = self.graph.edges[edge];
        let key = if atom.kind == AtomKind::State {
            (owner, atom.index, from)
        } else {
            (owner, atom.index, edge)
        };
        let cache = if atom.kind == AtomKind::State {
            &self.state
        } else {
            &self.action
        };
        if let Some(&value) = cache.get(&key) {
            return Ok(Some(value));
        }
        let predicate = &self.checker.claims[plan].plan.atoms[atom.index];
        let costly = matches!(
            predicate.test,
            AtomTest::Enabled { .. } | AtomTest::NegatedEnabled { .. }
        );
        if costly && !expensive {
            return Ok(None);
        }
        self.charge(if costly { ENABLED_COST } else { 1 })?;
        let graph = self.graph;
        let after = (atom.kind == AtomKind::Action).then_some(to);
        // The worker's truths of earlier traces, keyed by row ids.
        let rows = self.ids.get(from).copied().zip(match after {
            Some(to) => self.ids.get(to).copied(),
            None => Some(u32::MAX),
        });
        let remembered = rows.map(|rows| ((owner, atom.index), rows));
        let mut native = None;
        if let Some(evaluator) = self.native.as_deref_mut() {
            if let Some(truth) = remembered.and_then(|key| evaluator.remembered(&key)) {
                return Ok(Some(self.note(atom, key, truth)));
            }
            native = evaluator.compute(predicate, graph, from, after)?;
        }
        let value = match native {
            Some(value) => {
                if self.native.as_ref().is_some_and(|n| n.atoms.audits()) {
                    let reference = reference(self.model, predicate, graph, from, after);
                    if !matches!(reference, Ok(truth) if truth == value) {
                        return Err(Stop::Failed(Outcome::Internal(format!(
                            "native atom audit mismatch: simulation atom at {} ({:?}) on nodes {from}/{after:?}: native {value}, reference {}",
                            self.model.evaluator.location(predicate.pred.expr),
                            predicate.test,
                            match reference {
                                Ok(truth) => truth.to_string(),
                                Err(stop) => format!("{:?}", stop.outcome()),
                            }
                        ))));
                    }
                }
                value
            }
            None => match reference(self.model, predicate, graph, from, after) {
                // A violation is one of a fair behavior.
                Err(stop @ Stop::Unread(_))
                    if atom.index < fairness_atoms(&self.checker.claims[plan].plan) =>
                {
                    return Err(stop.outcome().map_or(Stop::Budget, Stop::Failed));
                }
                truth => truth?,
            },
        };
        if let (Some(evaluator), Some(remembered)) = (self.native.as_deref_mut(), remembered)
            && (native.is_some() || evaluator.pure(self.model, remembered.0, predicate))
        {
            evaluator.remember(remembered, value);
        }
        Ok(Some(self.note(atom, key, value)))
    }

    /// Caches `value` for this trace's later demands of the same atom.
    fn note(&mut self, atom: Atom, key: (usize, usize, usize), value: bool) -> bool {
        if atom.kind == AtomKind::State {
            self.state.insert(key, value);
        } else {
            self.action.insert(key, value);
        }
        value
    }

    /// A condition's truth on a trace-graph edge, evaluating `ENABLED`
    /// only when the cheaper atoms leave it undecided.
    fn condition(
        &mut self,
        claim: Option<usize>,
        arena: &[F],
        f: usize,
        edge: usize,
    ) -> Result<bool, Stop> {
        if let Some(value) = self.kleene(claim, arena, f, edge, false)? {
            return Ok(value);
        }
        Ok(self.kleene(claim, arena, f, edge, true)?.unwrap_or(false))
    }

    fn kleene(
        &mut self,
        claim: Option<usize>,
        arena: &[F],
        f: usize,
        edge: usize,
        expensive: bool,
    ) -> Result<Option<bool>, Stop> {
        Ok(match &arena[f] {
            F::Bool(b) => Some(*b),
            F::Lit(atom, positive) => self
                .atom(claim, *atom, edge, expensive)?
                .map(|v| v == *positive),
            F::And(cs) | F::Or(cs) => {
                let conjunction = matches!(arena[f], F::And(_));
                let mut unknown = false;
                for &c in cs {
                    match self.kleene(claim, arena, c, edge, expensive)? {
                        Some(v) if v != conjunction => return Ok(Some(v)),
                        Some(_) => {}
                        None => unknown = true,
                    }
                }
                (!unknown).then_some(conjunction)
            }
            F::Always(_) | F::Eventually(_) => {
                return Err(Stop::Failed(Outcome::Internal(
                    "temporal operator in a simulation acceptance condition".into(),
                )));
            }
        })
    }

    fn literals(
        &mut self,
        claim: Option<usize>,
        literals: &[Literal],
        kind: AtomKind,
        edge: usize,
    ) -> Result<bool, Stop> {
        for literal in literals.iter().filter(|l| l.atom.kind == kind) {
            if self.atom(claim, literal.atom, edge, true)? != Some(literal.positive) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn self_loop(&self, node: usize) -> usize {
        self.graph.edge_index[&(node, node)]
    }

    fn product(&mut self, automaton: &Compiled, claim: Option<usize>) -> Result<Product, Stop> {
        let tableau = &automaton.tableau;
        let mut product = Product {
            nodes: Vec::new(),
            edges: Vec::new(),
            out: Vec::new(),
            initial: Vec::new(),
        };
        let mut index: WordMap<Pn, usize> = WordMap::default();
        let start = self.graph.path[0];
        let mut queue = std::collections::VecDeque::new();
        for &root in &tableau.roots {
            let at = self.self_loop(start);
            if self.literals(claim, &tableau.nodes[root].literals, AtomKind::State, at)? {
                let id = product.nodes.len();
                product.nodes.push((start, root));
                product.out.push(Vec::new());
                index.insert((start, root), id);
                product.initial.push(id);
                queue.push_back(id);
            }
        }
        while let Some(id) = queue.pop_front() {
            self.charge(1)?;
            let (v, t) = product.nodes[id];
            for &edge in &self.graph.out[v] {
                if !self.literals(claim, &tableau.nodes[t].literals, AtomKind::Action, edge)? {
                    continue;
                }
                let w = self.graph.edges[edge].1;
                let at = self.self_loop(w);
                for &next in &tableau.nodes[t].successors {
                    if !self.literals(claim, &tableau.nodes[next].literals, AtomKind::State, at)? {
                        continue;
                    }
                    self.charge(1)?;
                    let target = if let Some(&target) = index.get(&(w, next)) {
                        target
                    } else {
                        let target = product.nodes.len();
                        product.nodes.push((w, next));
                        product.out.push(Vec::new());
                        index.insert((w, next), target);
                        queue.push_back(target);
                        target
                    };
                    let e = product.edges.len();
                    product.edges.push((id, target, edge));
                    product.out[id].push(e);
                }
            }
        }
        Ok(product)
    }

    /// Searches for an accepting lasso. With `witness`, returns the word as
    /// trace-graph nodes and the index its loop returns to.
    fn search(
        &mut self,
        automaton: &Compiled,
        claim: Option<usize>,
        witness: bool,
    ) -> Result<Option<(Vec<usize>, usize)>, Stop> {
        let product = self.product(automaton, claim)?;
        if product.nodes.is_empty() {
            return Ok(None);
        }
        let allowed = vec![true; product.edges.len()];
        let satisfied = vec![false; automaton.clauses.len()];
        let Some(accepting) = self.accept(automaton, claim, &product, &allowed, &satisfied)? else {
            return Ok(None);
        };
        if !witness {
            return Ok(Some((Vec::new(), 0)));
        }
        Ok(Some(lasso(&product, &accepting)))
    }

    /// Emerson-Lei acceptance over the strongly connected parts of the
    /// product restricted to `allowed` edges.
    fn accept(
        &mut self,
        automaton: &Compiled,
        claim: Option<usize>,
        product: &Product,
        allowed: &[bool],
        satisfied: &[bool],
    ) -> Result<Option<Accepting>, Stop> {
        let promises = automaton.tableau.promise_count;
        for part in components(product, allowed) {
            self.charge(part.len() as u64)?;
            let mut member = vec![false; product.nodes.len()];
            for &n in &part {
                member[n] = true;
            }
            let internal: Vec<usize> = part
                .iter()
                .flat_map(|&n| product.out[n].iter().copied())
                .filter(|&e| allowed[e] && member[product.edges[e].1])
                .collect();
            let Some(&first) = internal.first() else {
                continue;
            };
            let mut waypoints = Vec::new();
            let mut fulfilled = true;
            for promise in 0..promises {
                let Some(&n) = part
                    .iter()
                    .find(|&&n| automaton.tableau.nodes[product.nodes[n].1].fulfilled[promise])
                else {
                    fulfilled = false;
                    break;
                };
                waypoints.push(Waypoint::Node(n));
            }
            if !fulfilled {
                continue;
            }
            let mut open = None;
            for (number, clause) in automaton.clauses.iter().enumerate() {
                if satisfied[number] {
                    continue;
                }
                let mut met = None;
                'terms: for term in clause.iter().filter(|t| t.recur) {
                    for &e in &internal {
                        self.charge(1)?;
                        if self.condition(claim, &automaton.arena, term.cond, product.edges[e].2)? {
                            met = Some(e);
                            break 'terms;
                        }
                    }
                }
                let Some(e) = met else {
                    open = Some(number);
                    break;
                };
                waypoints.push(Waypoint::Edge(e));
            }
            let Some(open) = open else {
                waypoints.push(Waypoint::Edge(first));
                let mut allowed_here = vec![false; product.edges.len()];
                for &e in &internal {
                    allowed_here[e] = true;
                }
                return Ok(Some(Accepting {
                    allowed: allowed_here,
                    nodes: part,
                    waypoints,
                }));
            };
            // The open clause can hold only through one of its `<>[]` terms:
            // keep the part's edges where that term's condition holds.
            for term in automaton.clauses[open].iter().filter(|t| !t.recur) {
                let mut restricted = vec![false; product.edges.len()];
                for &e in &internal {
                    self.charge(1)?;
                    restricted[e] =
                        self.condition(claim, &automaton.arena, term.cond, product.edges[e].2)?;
                }
                let mut now = satisfied.to_vec();
                now[open] = true;
                if let Some(found) = self.accept(automaton, claim, product, &restricted, &now)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    /// The properties without a value somewhere on the trace, each once: those
    /// of `here`, which have none on the counterexample itself, and those of
    /// `open`. The counterexample violates `violated`.
    fn unevaluated(
        &self,
        here: &[(usize, Box<EvalError>)],
        violated: &[String],
        open: &[(usize, Box<EvalError>)],
    ) -> Vec<Unevaluated> {
        let mut named: Vec<Unevaluated> = Vec::new();
        let here = here.iter().map(|found| (found, Answer::Open));
        let open = open.iter().map(|found| (found, Answer::NotViolated));
        for ((claim, error), answer) in here.chain(open) {
            let name = &self.checker.claims[*claim].name;
            let answer = if violated.contains(name) {
                Answer::Violated
            } else {
                answer
            };
            if named.iter().all(|other| other.property != *name) {
                named.push(unevaluated(self.model, name, error, answer));
            }
        }
        named
    }

    /// Whether claim `index` is false on the word whose steps are `edges`.
    fn false_on(&mut self, index: usize, edges: &[usize], back_to: usize) -> Result<bool, Stop> {
        let claim = &self.checker.claims[index];
        let atoms = claim.plan.atoms.len();
        let mut state_rows = vec![vec![false; atoms]; edges.len()];
        let mut action_rows = vec![vec![false; atoms]; edges.len()];
        for &a in &claim.property_atoms {
            let atom = Atom {
                kind: claim.plan.atoms[a].kind,
                index: a,
            };
            for (position, &edge) in edges.iter().enumerate() {
                let value = self.atom(Some(index), atom, edge, true)?.unwrap_or(false);
                if atom.kind == AtomKind::State {
                    state_rows[position][a] = value;
                } else {
                    action_rows[position][a] = value;
                }
            }
        }
        let truth = claim
            .property
            .evaluate_word(&state_rows, &action_rows, back_to, WORD_CELLS)
            .map_err(|error| {
                Stop::Failed(Outcome::Unsupported(format!(
                    "simulation counterexample attribution: {error}"
                )))
            })?;
        Ok(!truth[0])
    }

    /// Compresses a found word, computes its false properties and builds
    /// the counterexample. Another property than `searched` that has no value
    /// on it is listed, as are those of `open`.
    fn word(
        &mut self,
        sequence: &[usize],
        back: usize,
        searched: usize,
        open: &[(usize, Box<EvalError>)],
    ) -> Result<Word, Stop> {
        // Remove consecutive repeats, cyclically within the loop.
        let mut states: Vec<usize> = Vec::new();
        let mut back_to = 0;
        for (position, &node) in sequence.iter().enumerate() {
            if states.last() != Some(&node) {
                states.push(node);
            }
            if position == back {
                back_to = states.len() - 1;
            }
        }
        while states.len() > back_to + 1 && states.last() == states.get(back_to) {
            states.pop();
        }
        let stuttering = states.len() == back_to + 1;
        let successor = |i: usize| if i + 1 < states.len() { i + 1 } else { back_to };
        let edges: Vec<usize> = (0..states.len())
            .map(|i| self.graph.edge_index[&(states[i], states[successor(i)])])
            .collect();
        let mut properties = Vec::new();
        let mut here = Open::new();
        let checker = self.checker;
        for (index, claim) in checker.claims.iter().enumerate() {
            let found = self.false_on(index, &edges, back_to).map(Some);
            let found = if index == searched {
                found?
            } else {
                self.unless_unread(index, found, &mut here)?
            };
            if found == Some(true) {
                properties.push(claim.name.clone());
            }
        }
        // Every TLA+ property is invariant under stuttering, so the
        // compressed word still violates the property it was found for.
        if !properties.contains(&checker.claims[searched].name) {
            return Err(Stop::Failed(Outcome::Unsupported(format!(
                "simulation counterexample for {} does not survive stuttering compression",
                checker.claims[searched].name
            ))));
        }
        // A loop's closing step comes last; stuttering takes no action.
        let steps = states.len() - usize::from(stuttering);
        let actions = (0..steps)
            .filter_map(|i| self.graph.edges[edges[i]].2)
            .collect();
        Ok(Word {
            states: states
                .iter()
                .map(|&n| self.graph.states[n].clone())
                .collect(),
            actions,
            ending: if stuttering {
                TemporalEnding::Stuttering
            } else {
                TemporalEnding::Lasso { back_to }
            },
            unevaluated: self.unevaluated(&here, &properties, open),
            properties,
        })
    }

    /// The length of the shortest prefix of the trace that no infinite
    /// extension can make satisfy claim `index`, if the trace has one.
    fn refutation(&mut self, index: usize) -> Result<Option<usize>, Stop> {
        let length = self.graph.path.len();
        if !self.refutes(index, length)? {
            return Ok(None);
        }
        // Refutation is monotone in the prefix.
        let (mut low, mut high) = (1, length);
        while low < high {
            let mid = low + (high - low) / 2;
            if self.refutes(index, mid)? {
                high = mid;
            } else {
                low = mid + 1;
            }
        }
        Ok(Some(high))
    }

    /// Three-valued truth of claim `index` on the first `length` trace
    /// states: false at the start means no extension satisfies it.
    fn refutes(&mut self, index: usize, length: usize) -> Result<bool, Stop> {
        let checker = self.checker;
        let (arena, top) = &checker.claims[index].positive;
        let mut memo: WordMap<usize, (Vec<bool>, Vec<bool>)> = WordMap::default();
        let (may, _) = self.prefix(index, arena, *top, length, &mut memo)?;
        Ok(!may[0])
    }

    fn prefix(
        &mut self,
        index: usize,
        arena: &Arena,
        f: usize,
        length: usize,
        memo: &mut WordMap<usize, (Vec<bool>, Vec<bool>)>,
    ) -> Result<(Vec<bool>, Vec<bool>), Stop> {
        if let Some(found) = memo.get(&f) {
            return Ok(found.clone());
        }
        self.charge(length as u64)?;
        let path = &self.graph.path;
        let result = match &arena.nodes[f] {
            F::Bool(b) => (vec![*b; length], vec![*b; length]),
            F::Lit(atom, positive) => {
                let mut may = vec![true; length];
                let mut must = vec![false; length];
                for i in 0..length {
                    let edge = if atom.kind == AtomKind::State {
                        self.graph.edge_index[&(path[i], path[i])]
                    } else if i + 1 < length {
                        self.graph.edge_index[&(path[i], path[i + 1])]
                    } else {
                        continue;
                    };
                    let value = self.atom(Some(index), *atom, edge, true)? == Some(*positive);
                    may[i] = value;
                    must[i] = value;
                }
                (may, must)
            }
            F::And(cs) | F::Or(cs) => {
                let conjunction = matches!(arena.nodes[f], F::And(_));
                let mut may = vec![conjunction; length];
                let mut must = vec![conjunction; length];
                for &c in cs {
                    let (m, n) = self.prefix(index, arena, c, length, memo)?;
                    for i in 0..length {
                        if conjunction {
                            may[i] &= m[i];
                            must[i] &= n[i];
                        } else {
                            may[i] |= m[i];
                            must[i] |= n[i];
                        }
                    }
                }
                (may, must)
            }
            F::Always(c) => {
                let (mut may, _) = self.prefix(index, arena, *c, length, memo)?;
                for i in (0..length.saturating_sub(1)).rev() {
                    may[i] = may[i] && may[i + 1];
                }
                (may, vec![false; length])
            }
            F::Eventually(c) => {
                let (_, mut must) = self.prefix(index, arena, *c, length, memo)?;
                for i in (0..length.saturating_sub(1)).rev() {
                    must[i] = must[i] || must[i + 1];
                }
                (vec![true; length], must)
            }
        };
        memo.insert(f, result.clone());
        Ok(result)
    }
}

/// A multiplicative hasher for keys made of machine words.
#[derive(Default)]
struct WordHasher(u64);

impl Hasher for WordHasher {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 29)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }

    fn write_u32(&mut self, x: u32) {
        self.write_u64(u64::from(x));
    }

    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }

    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

type WordMap<K, V> = HashMap<K, V, BuildHasherDefault<WordHasher>>;

/// Distinct rows a worker numbers before it forgets its rows and truths.
const ROW_IDS: usize = 1 << 16;

/// Native truths a worker keeps before it forgets them.
const TRUTHS: usize = 1 << 19;

/// One worker's native atom evaluator (see [`Checker::native`]), with the
/// atom truths it already computed. An atom's truth is a function of its
/// input rows, and equal interned rows are equal values, so a truth computed
/// on one trace answers the same demand on any later trace of this worker.
/// Kept truths are native ones, whose plans are admitted effect-free, and
/// dive-eval truths of atoms that can have no side effect; none is kept
/// under the native atom audit, which evaluates every demand.
pub(crate) struct NativeTemporal {
    atoms: NativeAtoms,
    control: Arc<EvaluationControl>,
    /// A worker-wide id and the value of each interned row seen.
    ids: WordMap<Box<[Handle]>, (u32, StateVals)>,
    /// `((owner, atom), (before, after))` row ids to truth; `after` is
    /// `u32::MAX` for a state atom.
    truths: WordMap<Remembered, bool>,
    /// Whether each `(owner, atom)` can have no side effect.
    pure: WordMap<(usize, usize), bool>,
}

/// `((owner, atom), (before, after))`: an atom demand by row ids.
type Remembered = ((usize, usize), (u32, u32));

impl NativeTemporal {
    /// The worker-wide row id of each node of `graph`. Both tables are
    /// forgotten together, between traces, when either is full.
    fn node_ids(&mut self, graph: &TraceGraph) -> Vec<u32> {
        if self.atoms.audits() {
            return Vec::new();
        }
        if self.ids.len() >= ROW_IDS || self.truths.len() >= TRUTHS {
            self.ids = WordMap::default();
            self.truths = WordMap::default();
        }
        graph
            .rows
            .iter()
            .zip(&graph.states)
            .map(|(row, state)| {
                if let Some(&(id, _)) = self.ids.get(row.as_slice()) {
                    return id;
                }
                let id = u32::try_from(self.ids.len()).unwrap_or(u32::MAX - 1);
                self.ids.insert(row.as_slice().into(), (id, state.clone()));
                id
            })
            .collect()
    }

    /// The value of an interned row: the one this worker converted before,
    /// else `convert`'s. Equal interned rows are equal values.
    ///
    /// # Errors
    /// `convert`'s.
    pub(crate) fn state(
        &mut self,
        row: &[Handle],
        convert: impl FnOnce() -> Result<StateVals, String>,
    ) -> Result<StateVals, String> {
        if let Some((_, state)) = self.ids.get(row) {
            return Ok(state.clone());
        }
        let state = convert()?;
        if self.ids.len() < ROW_IDS {
            let id = u32::try_from(self.ids.len()).unwrap_or(u32::MAX - 1);
            self.ids.insert(row.into(), (id, state.clone()));
        }
        Ok(state)
    }

    fn remembered(&self, key: &Remembered) -> Option<bool> {
        self.truths.get(key).copied()
    }

    fn remember(&mut self, key: Remembered, truth: bool) {
        self.truths.insert(key, truth);
    }

    /// Whether evaluating `predicate` by dive-eval can have no side effect
    /// (output, registers, randomness, time, I/O or checker state), so its
    /// truth on equal rows is the same on every trace.
    fn pure(&mut self, model: &Model, atom: (usize, usize), predicate: &PredicateAtom) -> bool {
        *self.pure.entry(atom).or_insert_with(|| {
            let ev = &model.evaluator;
            let sub = match predicate.test {
                AtomTest::Enabled { sub } => sub,
                AtomTest::Nonstuttering { sub } => Some(sub),
                AtomTest::NegatedEnabled { action } => Some(action),
                AtomTest::Predicate => None,
            };
            !ev.impure_after_startup(predicate.pred.expr)
                && sub.is_none_or(|sub| !ev.impure_after_startup(sub))
                && !ev.scope_has_effects(&predicate.pred.scope)
                && !ev.scope_shares_side_effects(&predicate.pred.scope)
        })
    }

    fn compute(
        &mut self,
        predicate: &PredicateAtom,
        graph: &TraceGraph,
        from: usize,
        to: Option<usize>,
    ) -> Result<Option<bool>, Stop> {
        let Some(before) = graph.rows.get(from) else {
            return Ok(None);
        };
        let after = match to {
            Some(to) => match graph.rows.get(to) {
                Some(row) => Some(row.as_slice()),
                None => return Ok(None),
            },
            None => None,
        };
        self.atoms
            .evaluate(predicate, before, after, &self.control)
            .map_err(|error| {
                Stop::Failed(match error {
                    AnalysisError::Stopped(_) | AnalysisError::BudgetMeasurement(_) => {
                        Outcome::Canceled
                    }
                    other => {
                        Outcome::Internal(format!("simulation native temporal predicate: {other}"))
                    }
                })
            })
    }
}

/// The dive-eval evaluator's truth of `predicate` on node `from` (and `to`
/// for an action atom).
fn reference(
    model: &Model,
    predicate: &PredicateAtom,
    graph: &TraceGraph,
    from: usize,
    to: Option<usize>,
) -> Result<bool, Stop> {
    let states = &graph.states;
    let st = match to {
        None => St::state(states[from].clone()),
        Some(to) => St::action(states[from].clone(), states[to].clone()),
    };
    predicate.evaluate(model, &st).map_err(|error| {
        if error.interruption().is_some() {
            Stop::Failed(Outcome::Canceled)
        } else if error.class() == ErrorClass::Bug {
            Stop::Failed(Outcome::Unsupported(format!(
                "simulation temporal predicate evaluation: {}",
                error.message()
            )))
        } else {
            Stop::Unread(Box::new(error))
        }
    })
}

/// What the report says about `property`, which `error` leaves without a value
/// somewhere on the trace of a counterexample that gives `answer`.
fn unevaluated(model: &Model, property: &str, error: &EvalError, answer: Answer) -> Unevaluated {
    let location = dive_runtime::position(error, &model.ir)
        .unwrap_or_else(|| "an unknown position".to_owned());
    let what = match (answer, error.is_of_specification()) {
        (Answer::Open, true) => "cannot be evaluated on this behavior",
        (Answer::Open, false) => "was not checked on this behavior",
        (Answer::NotViolated, true) => "cannot be evaluated in some state or step",
        (Answer::NotViolated, false) => "was not checked in some state or step",
        (Answer::Violated, true) => "is violated, and cannot be evaluated in some state or step",
        (Answer::Violated, false) => "is violated, and was not checked in some state or step",
    };
    let note = format!(
        "The temporal property {property} {what}, at {location}: {}",
        error.message()
    );
    Unevaluated {
        property: property.to_owned(),
        cause: error
            .is_of_specification()
            .then(|| (error.ec().code(), location)),
        note,
        answer,
    }
}

/// Strongly connected parts of the product restricted to `allowed` edges,
/// in a deterministic order (Tarjan's algorithm, iteratively).
fn components(product: &Product, allowed: &[bool]) -> Vec<Vec<usize>> {
    let n = product.nodes.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut parts = Vec::new();
    let mut next = 0;
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut frames: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut position)) = frames.last_mut() {
            if let Some(&e) = product.out[v].get(*position) {
                *position += 1;
                if !allowed[e] {
                    continue;
                }
                let w = product.edges[e].1;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                frames.pop();
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut part = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        part.push(w);
                        if w == v {
                            break;
                        }
                    }
                    part.sort_unstable();
                    parts.push(part);
                }
            }
        }
    }
    parts.sort_by_key(|part| part[0]);
    parts
}

/// A breadth-first path of product edges from any of `from` to a node
/// satisfying `goal`, over `allowed` edges; the nodes after the start.
fn path_to(
    product: &Product,
    from: &[usize],
    allowed: &dyn Fn(usize) -> bool,
    goal: &dyn Fn(usize) -> bool,
) -> Option<(usize, Vec<usize>)> {
    let mut parent: WordMap<usize, Option<usize>> = WordMap::default();
    let mut queue = std::collections::VecDeque::new();
    for &s in from {
        if goal(s) {
            return Some((s, Vec::new()));
        }
        parent.insert(s, None);
        queue.push_back(s);
    }
    while let Some(v) = queue.pop_front() {
        for &e in &product.out[v] {
            let w = product.edges[e].1;
            if !allowed(e) || parent.contains_key(&w) {
                continue;
            }
            parent.insert(w, Some(v));
            if goal(w) {
                let mut nodes = vec![w];
                let mut at = v;
                while let Some(Some(p)) = parent.get(&at) {
                    nodes.push(at);
                    at = *p;
                }
                nodes.reverse();
                return Some((at, nodes));
            }
            queue.push_back(w);
        }
    }
    None
}

/// The lasso of an accepting part: a shortest prefix to the part, then a
/// cycle through every waypoint, as trace-graph nodes, and the index the
/// loop returns to.
fn lasso(product: &Product, accepting: &Accepting) -> (Vec<usize>, usize) {
    let mut member = vec![false; product.nodes.len()];
    for &n in &accepting.nodes {
        member[n] = true;
    }
    // Every product node was reached from an initial node.
    let (mut sequence, entry) = match path_to(product, &product.initial, &|_| true, &|n| member[n])
    {
        Some((start, nodes)) => {
            let mut sequence = vec![start];
            sequence.extend(nodes);
            let entry = sequence.pop().unwrap_or(start);
            (sequence, entry)
        }
        None => (Vec::new(), accepting.nodes[0]),
    };
    let inside = |e: usize| accepting.allowed[e];
    let mut cycle = vec![entry];
    let mut at = entry;
    for waypoint in &accepting.waypoints {
        let target = match *waypoint {
            Waypoint::Node(n) => n,
            Waypoint::Edge(e) => product.edges[e].0,
        };
        if let Some((_, nodes)) = path_to(product, &[at], &inside, &|n| n == target) {
            cycle.extend(nodes);
            at = target;
        }
        if let Waypoint::Edge(e) = *waypoint {
            at = product.edges[e].1;
            cycle.push(at);
        }
    }
    if at != entry
        && let Some((_, nodes)) = path_to(product, &[at], &inside, &|n| n == entry)
    {
        cycle.extend(nodes);
    }
    // The cycle ends where it started; the loop returns there.
    cycle.pop();
    let back = sequence.len();
    sequence.extend(cycle);
    (sequence.iter().map(|&n| product.nodes[n].0).collect(), back)
}
