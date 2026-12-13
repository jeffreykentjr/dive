//! The coordinator's reachable product, explored on the fly.
//!
//! Discovery retains product vertices in `(behavior vertex, tableau node)`
//! order. Rows come from the behavior graph, tableau and supplied labels.
//! Behavior edges keep their row order and tableau successors keep construction
//! order. Multiple fairness alternatives may retain a bounded copy of these
//! ordered rows. Discovery and acceptance use the same limits in both cases.

use super::{
    AcceptancePolicy, BehaviorView, CompactAcceptance, Limits, Ordered, ProductError, TruthAccess,
    budget, csr, pair_order,
};
use crate::formula::{AtomKind, CycleConditions, Tableau};
use crate::search::{
    AcceptanceAccess, Adjacency, Lasso, LassoSearch, Poll, SearchError, Step, edge_at,
};
use std::collections::{BTreeSet, HashSet};

mod condition_words;
use condition_words::ConditionWords;
mod repeated_rows;
mod streett;
mod streett_components;
use repeated_rows::RepeatedRows;
pub(crate) use streett_components::StreettWords;

/// Discovery uses a dense bitset while it costs at most this many tableau
/// nodes per behavior vertex (64 bytes), and an exact hash set beyond that.
const DENSE_NODES: usize = 512;

enum Seen {
    Dense { words: Vec<u64>, width: usize },
    Sparse(HashSet<(usize, usize)>),
}

impl Seen {
    fn new(vertices: usize, width: usize) -> Result<Self, ProductError> {
        if width <= DENSE_NODES
            && let Some(bits) = vertices.checked_mul(width)
        {
            let len = bits.div_ceil(64);
            let mut words = csr::reserve(len)?;
            while words.len() < len {
                csr::poll()?;
                words.resize(words.len().saturating_add(1 << 16).min(len), 0);
            }
            return Ok(Self::Dense { words, width });
        }
        Ok(Self::Sparse(HashSet::new()))
    }

    /// The dense index already names pairs in Cartesian order. Walk its set
    /// bits directly. Sparse discovery retains the ordinary cancellable sort.
    fn order(self, pairs: &mut [(usize, usize)]) -> Result<Option<Vec<usize>>, ProductError> {
        let Self::Dense { words, width } = self else {
            drop(self);
            return pair_order::cartesian(pairs).map(|(order, _)| Some(order));
        };
        if width == 0 || words.len() > pairs.len().saturating_mul(8).saturating_add(1024) {
            drop(words);
            return pair_order::cartesian(pairs).map(|(order, _)| Some(order));
        }
        let mut written = 0usize;
        for (block, mut bits) in words.into_iter().enumerate() {
            if block.is_multiple_of(1024) {
                csr::poll()?;
            }
            while bits != 0 {
                if written.is_multiple_of(1024) {
                    csr::poll()?;
                }
                let position = block * 64 + bits.trailing_zeros() as usize;
                let pair = pairs
                    .get_mut(written)
                    .ok_or_else(|| ProductError::Shape("extra discovered pair bit".into()))?;
                *pair = (position / width, position % width);
                written += 1;
                bits &= bits - 1;
            }
        }
        if written != pairs.len() {
            return Err(ProductError::Shape("missing discovered pair bit".into()));
        }
        Ok(None)
    }

    /// Records the pair and reports whether it was new.
    fn insert(&mut self, v: usize, n: usize, pairs: usize) -> Result<bool, ProductError> {
        match self {
            Self::Dense { words, width } => {
                let bit = v * *width + n;
                let (word, mask) = (bit / 64, 1_u64 << (bit % 64));
                let new = words[word] & mask == 0;
                words[word] |= mask;
                Ok(new)
            }
            Self::Sparse(set) => {
                if set.contains(&(v, n)) {
                    return Ok(false);
                }
                pairs
                    .checked_add(1)
                    .and_then(|n| n.checked_mul(size_of::<(usize, usize)>()))
                    .ok_or(ProductError::Limit("product pair index bytes"))?;
                set.try_reserve(1)
                    .map_err(|_| ProductError::Limit("product pair index allocation"))?;
                set.insert((v, n));
                Ok(true)
            }
        }
    }
}

struct Discovery<'a, T: TruthAccess> {
    graph: BehaviorView<'a>,
    tableau: &'a Tableau,
    labels: &'a T,
    limits: Limits,
    policy: AcceptancePolicy,
    seen: Seen,
    pairs: Vec<(usize, usize)>,
    edge_count: usize,
    steps: usize,
}

impl<T: TruthAccess> Discovery<'_, T> {
    fn inspect(&mut self) -> Result<(), ProductError> {
        if crate::budget::exhausted() {
            return Err(ProductError::Limit(crate::budget::EXHAUSTED));
        }
        self.steps = self
            .steps
            .checked_add(1)
            .filter(|s| *s <= self.limits.steps)
            .ok_or(ProductError::Limit("transition steps"))?;
        Ok(())
    }

    // The materialized builder's acceptance admission: promise columns plus
    // one logical cell per retained edge.
    fn acceptance_cells(&self, size: usize, edges: usize) -> Result<(), ProductError> {
        if let AcceptancePolicy::Buffers { bytes, .. } = self.policy {
            return budget::fits_layout(size, self.tableau.promise_count, bytes);
        }
        size.checked_mul(self.tableau.promise_count)
            .and_then(|n| n.checked_add(edges))
            .filter(|n| *n <= self.limits.acceptance_cells)
            .ok_or(ProductError::Limit("acceptance cells"))?;
        Ok(())
    }

    fn visit(&mut self, v: usize, n: usize) -> Result<(), ProductError> {
        let size = self
            .pairs
            .len()
            .checked_add(1)
            .ok_or(ProductError::Limit("vertices"))?;
        if !self.seen.insert(v, n, self.pairs.len())? {
            return Ok(());
        }
        if size > self.limits.vertices {
            return Err(ProductError::Limit("vertices"));
        }
        self.acceptance_cells(size, self.edge_count)?;
        csr::grow(&mut self.pairs, 1)?;
        self.pairs.push((v, n));
        Ok(())
    }

    fn expand(&mut self, id: usize) -> Result<(), ProductError> {
        self.inspect()?;
        let (v, n) = self.pairs[id];
        let node = &self.tableau.nodes[n];
        for e in 0..self.graph.row_len(v) {
            self.inspect()?;
            let target = self
                .graph
                .target(v, e)
                .ok_or_else(|| ProductError::Shape("missing behavior target".into()))?;
            if !actions_hold(self.tableau, self.labels, n, v, e) {
                continue;
            }
            for &next in &node.successors {
                self.inspect()?;
                if !fits_state(self.tableau, self.labels, target, next) {
                    continue;
                }
                self.edge_count = self
                    .edge_count
                    .checked_add(1)
                    .filter(|n| *n <= self.limits.edges)
                    .ok_or(ProductError::Limit("edges"))?;
                self.acceptance_cells(self.pairs.len(), self.edge_count)?;
                self.visit(target, next)?;
            }
        }
        Ok(())
    }
}

fn fits_state(tableau: &Tableau, labels: &impl TruthAccess, v: usize, n: usize) -> bool {
    tableau.nodes[n].literals.iter().all(|lit| {
        lit.atom.kind != AtomKind::State || labels.state(lit.atom.index, v) == lit.positive
    })
}

// A node's action literals constrain the edge leaving its word position.
fn actions_hold(
    tableau: &Tableau,
    labels: &impl TruthAccess,
    n: usize,
    v: usize,
    e: usize,
) -> bool {
    tableau.nodes[n].literals.iter().all(|lit| {
        lit.atom.kind != AtomKind::Action || labels.action(lit.atom.index, v, e) == lit.positive
    })
}

/// A reachable product whose edges are recomputed on demand. Vertex ids,
/// roots, edge order and acceptance are those of the materialized product.
pub(crate) struct ImplicitProduct<'a, T: TruthAccess> {
    graph: BehaviorView<'a>,
    tableau: &'a Tableau,
    labels: &'a T,
    /// Behavior vertex of each product vertex.
    states: Vec<usize>,
    /// Tableau node of each product vertex; ascending within a behavior vertex.
    nodes: Vec<usize>,
    /// Product ids of behavior vertex `v` are `offsets[v]..offsets[v + 1]`.
    offsets: Vec<usize>,
    roots: Vec<usize>,
    edge_count: usize,
    acceptance: CompactAcceptance,
    limits: Limits,
    policy: AcceptancePolicy,
    /// Setup work is cumulative; alternative scratch buffers live sequentially.
    solution_setup_work: std::cell::Cell<usize>,
}

impl<'a, T: TruthAccess> ImplicitProduct<'a, T> {
    /// Discovers the reachable product of `graph` and `tableau`, as the
    /// materialized `CompactProduct` does.
    pub(crate) fn new(
        graph: impl Into<BehaviorView<'a>>,
        tableau: &'a Tableau,
        labels: &'a T,
        limits: Limits,
        policy: AcceptancePolicy,
    ) -> Result<Self, ProductError> {
        let graph = graph.into();
        super::validate(graph, tableau, labels)?;
        let mut discovery = Discovery {
            graph,
            tableau,
            labels,
            limits,
            policy,
            seen: Seen::new(graph.vertex_count(), tableau.nodes.len())?,
            pairs: Vec::new(),
            edge_count: 0,
            steps: 0,
        };
        let mut root_pairs = BTreeSet::new();
        for &v in graph.roots() {
            for &n in &tableau.roots {
                discovery.inspect()?;
                if fits_state(tableau, labels, v, n) {
                    discovery.visit(v, n)?;
                    root_pairs.insert((v, n));
                }
            }
        }
        let mut cursor = 0;
        while cursor < discovery.pairs.len() {
            discovery.expand(cursor)?;
            cursor += 1;
        }
        Self::finish(discovery, &root_pairs)
    }

    // Orders the discovered pairs, materializes promise columns under the
    // acceptance policy and indexes each behavior vertex's product ids.
    fn finish(
        discovery: Discovery<'a, T>,
        root_pairs: &BTreeSet<(usize, usize)>,
    ) -> Result<Self, ProductError> {
        let Discovery {
            graph,
            tableau,
            labels,
            limits,
            policy,
            seen,
            mut pairs,
            edge_count,
            ..
        } = discovery;
        // Discovery order never chooses the witness: ids follow the
        // Cartesian `(behavior vertex, tableau node)` order.
        let ordered = seen.order(&mut pairs)?;
        let input = Ordered {
            pairs: &pairs,
            order: ordered.as_deref(),
        };
        let acceptance = match policy {
            AcceptancePolicy::Cells => CompactAcceptance::new(&input, tableau),
            AcceptancePolicy::Buffers { bytes, work } => {
                budget::materialize(&input, tableau, bytes, work)?
            }
        };
        let mut states = csr::reserve(pairs.len())?;
        let mut nodes = csr::reserve(pairs.len())?;
        for (position, (v, n)) in input.iter().enumerate() {
            if position.is_multiple_of(1024) {
                csr::poll()?;
            }
            states.push(v);
            nodes.push(n);
        }
        drop(ordered);
        drop(pairs);
        let vertices = graph.vertex_count();
        let mut offsets = csr::reserve(
            vertices
                .checked_add(1)
                .ok_or(ProductError::Limit("product adjacency bytes"))?,
        )?;
        offsets.push(0);
        let mut id = 0;
        for v in 0..vertices {
            if v.is_multiple_of(1024) {
                csr::poll()?;
            }
            while id < states.len() && states[id] == v {
                id += 1;
            }
            offsets.push(id);
        }
        if id != states.len() {
            return Err(ProductError::Shape("product vertex outside graph".into()));
        }
        let mut roots = csr::reserve(root_pairs.len())?;
        let mut product = Self {
            graph,
            tableau,
            labels,
            states,
            nodes,
            offsets,
            roots: Vec::new(),
            edge_count,
            acceptance,
            limits,
            policy,
            solution_setup_work: std::cell::Cell::new(0),
        };
        for &(v, n) in root_pairs {
            csr::poll()?;
            roots.push(
                product
                    .id(v, n)
                    .ok_or_else(|| ProductError::Shape("product root was not discovered".into()))?,
            );
        }
        product.roots = roots;
        Ok(product)
    }

    fn id(&self, v: usize, n: usize) -> Option<usize> {
        let start = self.offsets[v];
        self.nodes[start..self.offsets[v + 1]]
            .binary_search(&n)
            .ok()
            .map(|i| start + i)
    }

    /// The behavior vertices of a shortest path from a root to a product
    /// vertex whose tableau node satisfies `target`, found by breadth-first
    /// search in root and row order.
    ///
    /// # Errors
    /// An inconsistent row, an allocation failure or the run budget.
    pub(crate) fn shortest_path_to(
        &self,
        target: impl Fn(usize) -> bool,
    ) -> Result<Option<Vec<usize>>, ProductError> {
        let count = self.states.len();
        let mut parent: Vec<usize> = Vec::new();
        parent
            .try_reserve_exact(count)
            .map_err(|_| ProductError::Limit("product path allocation"))?;
        parent.resize(count, usize::MAX);
        let mut queue = std::collections::VecDeque::new();
        for &root in &self.roots {
            if parent[root] == usize::MAX {
                parent[root] = root;
                queue.push_back(root);
            }
        }
        while let Some(v) = queue.pop_front() {
            if crate::budget::exhausted() {
                return Err(ProductError::Limit(crate::budget::EXHAUSTED));
            }
            if target(self.nodes[v]) {
                let mut path = vec![self.states[v]];
                let mut at = v;
                while parent[at] != at {
                    at = parent[at];
                    path.push(self.states[at]);
                }
                path.reverse();
                return Ok(Some(path));
            }
            let mut cursor = self.cursor(v);
            while let Some((to, _)) = self.advance(v, &mut cursor).map_err(ProductError::Search)? {
                if parent[to] == usize::MAX {
                    parent[to] = v;
                    queue.push_back(to);
                }
            }
        }
        Ok(None)
    }

    /// Product vertices and the edges a full row walk would yield.
    #[cfg(test)]
    pub(crate) fn dimensions(&self) -> (usize, usize) {
        (self.states.len(), self.edge_count)
    }

    /// Search all alternatives of this tableau with the same unrestricted prefix paths.
    pub(crate) fn find_lasso_in_alternatives(
        &self,
        labels: &impl TruthAccess,
        alternatives: &[CycleConditions],
    ) -> Result<Option<Lasso>, ProductError> {
        let bytes = crate::budget::optional_buffer_limit();
        if alternatives.len() > 1
            && let Some(rows) = RepeatedRows::build(self, bytes)?
        {
            return self.search_rows(
                &rows,
                labels,
                alternatives,
                bytes.saturating_sub(rows.buffer_bytes()),
            );
        }
        self.search_rows(self, labels, alternatives, bytes)
    }

    fn search_rows(
        &self,
        graph: &impl Adjacency,
        labels: &impl TruthAccess,
        alternatives: &[CycleConditions],
        mut bytes: usize,
    ) -> Result<Option<Lasso>, ProductError> {
        let mut empty = false;
        if let Some(offsets) = self.graph.csr_offsets()
            && let Some(words) = ConditionWords::build(offsets, alternatives, labels, &mut bytes)?
        {
            empty = match words.rules_out(graph, self, bytes) {
                Ok(empty) => empty,
                Err(SearchError::Allocation) => false,
                Err(error) => return Err(ProductError::search(error)),
            };
        }
        let mut search = LassoSearch::new(graph);
        for conditions in alternatives {
            csr::poll()?;
            if let Some(lasso) = self.search_alternative(labels, conditions, &mut search, empty)? {
                return Ok(Some(lasso));
            }
        }
        csr::poll()?;
        Ok(None)
    }

    #[cfg(test)]
    /// Finds an accepting lasso under one alternative's cycle conditions, as
    /// the materialized `CompactProduct::find_lasso_with_conditions` does, and projects
    /// it onto behavior states and original edge positions.
    pub(crate) fn find_lasso_with_conditions(
        &self,
        labels: &impl TruthAccess,
        conditions: &CycleConditions,
    ) -> Result<Option<Lasso>, ProductError> {
        self.find_lasso_in_alternatives(labels, std::slice::from_ref(conditions))
    }

    fn search_alternative(
        &self,
        labels: &impl TruthAccess,
        conditions: &CycleConditions,
        search: &mut LassoSearch<'_, impl Adjacency>,
        empty: bool,
    ) -> Result<Option<Lasso>, ProductError> {
        let lasso = if conditions.always.is_empty() && conditions.recurring.is_empty() {
            if empty {
                return Ok(None);
            }
            search.find(self).map_err(ProductError::search)?
        } else {
            let scratch = super::solution_scratch(
                &self.acceptance,
                labels,
                conditions,
                self.policy,
                || self.admit_cells(conditions.recurring.len()),
                &self.solution_setup_work,
            )?;
            if empty {
                // Charge each alternative's ordinary acceptance admission before concluding.
                return Ok(None);
            }
            let conditioned = super::Conditioned {
                product: self,
                labels,
                conditions,
                scratch: std::cell::RefCell::new(scratch),
            };
            search.find(&conditioned).map_err(ProductError::search)?
        };
        lasso.map(|lasso| self.project(&lasso)).transpose()
    }

    // The materialized product's logical-cell admission for a solution.
    fn admit_cells(&self, recurring: usize) -> Result<(), ProductError> {
        if self.policy != AcceptancePolicy::Cells {
            return Ok(());
        }
        self.acceptance
            .states
            .len()
            .checked_mul(self.states.len())
            .and_then(|states| {
                recurring
                    .checked_add(1)
                    .and_then(|actions| actions.checked_mul(self.edge_count))
                    .and_then(|actions| states.checked_add(actions))
            })
            .filter(|cells| *cells <= self.limits.acceptance_cells)
            .ok_or(ProductError::Limit("acceptance cells"))?;
        Ok(())
    }

    fn project(&self, lasso: &Lasso) -> Result<Lasso, ProductError> {
        let mut poll = Poll::default();
        let project = |steps: &[Step], poll: &mut Poll| -> Result<Vec<Step>, ProductError> {
            let mut projected = csr::reserve(steps.len())?;
            for step in steps {
                let (_, edge) =
                    edge_at(self, step.from, step.edge, poll).map_err(ProductError::search)?;
                projected.push(Step {
                    from: self.states[step.from],
                    edge,
                    to: self.states[step.to],
                });
            }
            Ok(projected)
        };
        Ok(Lasso {
            root: self.states[lasso.root],
            entry: self.states[lasso.entry],
            prefix: project(&lasso.prefix, &mut poll)?,
            cycle: project(&lasso.cycle, &mut poll)?,
        })
    }
}

impl<T: TruthAccess> Adjacency for ImplicitProduct<'_, T> {
    /// `(behavior edge, tableau successor position)` of the next candidate.
    type Cursor = (usize, usize);

    fn vertex_count(&self) -> usize {
        self.states.len()
    }

    fn roots(&self) -> &[usize] {
        &self.roots
    }

    fn cursor(&self, _: usize) -> (usize, usize) {
        (0, 0)
    }

    fn advance(
        &self,
        source: usize,
        cursor: &mut (usize, usize),
    ) -> Result<Option<(usize, usize)>, SearchError> {
        let (v, n) = (self.states[source], self.nodes[source]);
        let successors = &self.tableau.nodes[n].successors;
        let row = self.graph.row_len(v);
        loop {
            let (e, j) = *cursor;
            if e >= row {
                return Ok(None);
            }
            if j >= successors.len()
                || (j == 0 && !actions_hold(self.tableau, self.labels, n, v, e))
            {
                *cursor = (e + 1, 0);
                continue;
            }
            *cursor = (e, j + 1);
            let target = self
                .graph
                .target(v, e)
                .ok_or(SearchError::Invariant("missing behavior target"))?;
            let next = successors[j];
            if !fits_state(self.tableau, self.labels, target, next) {
                continue;
            }
            let to = self.id(target, next).ok_or(SearchError::Invariant(
                "product successor was not discovered",
            ))?;
            return Ok(Some((to, e)));
        }
    }
}

// Labels are original behavior edges; every product edge may recur and only
// promises label vertices. Cycle conditions are added by `Conditioned`.
impl<T: TruthAccess> AcceptanceAccess for ImplicitProduct<'_, T> {
    fn state_count(&self) -> usize {
        self.acceptance.states.len()
    }

    fn action_count(&self) -> usize {
        0
    }

    fn recurrent(&self, _: usize, _: usize) -> bool {
        true
    }

    fn state(&self, condition: usize, vertex: usize) -> bool {
        super::bit(&self.acceptance.states[condition], vertex)
    }

    fn action(&self, _: usize, _: usize, _: usize) -> bool {
        false
    }
}

impl<T: TruthAccess> super::BehaviorEdges for ImplicitProduct<'_, T> {
    fn behavior_edge(&self, source: usize, edge: usize) -> (usize, usize) {
        (self.states[source], edge)
    }
}

#[cfg(test)]
mod tests;
