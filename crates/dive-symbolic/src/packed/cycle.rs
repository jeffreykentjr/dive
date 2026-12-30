//! Fair cycles in the product of a packed graph with a tableau.
//!
//! A vertex is a reached state with a tableau node, numbered
//! `state * nodes + node`. An edge is a move of the program between states of
//! the graph, or a stuttering step, that the source node's literals allow,
//! to any following node. The caller has lowered every predicate to a
//! decision diagram on the source row, one per move
//! ([`Obligation`]).
//!
//! # The search
//!
//! Strongly connected components come from an iterative form of Pearce's
//! one-array algorithm ("A space-efficient algorithm for finding strongly
//! connected components", 2016): 4 bytes per vertex, plus 24 bytes per vertex
//! of the current depth-first path and 4 per vertex of an open component.
//! A component has a fair cycle when one of its edges meets each recurring
//! condition, one of its nodes fulfills each promise, and each strong
//! fairness pair either recurs or persists. Where a pair does neither, the
//! edges that break its persistence are removed and the component is
//! decomposed again. Each such step fixes one more pair, so there are at
//! most as many as pairs.
//!
//! Successors are computed again on every visit. No edge is stored.

use std::cell::Cell;

use super::graph::{Graph, Room, fits, too_long};
use super::mask::{self, Step};
use super::program::{Action, Dag, Edge, Program};
use super::search::{CHUNK, out_of_memory};
use super::word::Packed;
use crate::error::Error;
use crate::limits::Limits;

/// A tableau node on packed rows.
pub(crate) struct Node {
    /// The state literals.
    pub(crate) holds: Edge,
    /// The action literals, per move.
    pub(crate) steps: Vec<Edge>,
    pub(crate) successors: Vec<u16>,
    pub(crate) fulfilled: Vec<bool>,
}

/// One way for a cycle to violate the property.
pub(crate) struct Fairness {
    /// What every edge of the cycle satisfies, per move.
    pub(crate) always: Vec<Edge>,
    /// What some edge of the cycle satisfies, each per move.
    pub(crate) recurring: Vec<Vec<Edge>>,
}

pub(crate) struct Component {
    pub(crate) nodes: Vec<Node>,
    pub(crate) roots: Vec<u16>,
    pub(crate) promises: usize,
    pub(crate) alternatives: Vec<Fairness>,
}

/// The negation of one property. The last move is stuttering.
pub(crate) struct Obligation {
    /// The nodes of every predicate below.
    pub(crate) dag: Dag,
    pub(crate) components: Vec<Component>,
    /// Strong fairness: persistent and recurring, per move.
    pub(crate) pairs: Vec<(Vec<Edge>, Vec<Edge>)>,
}

/// The program's distinct moves.
pub(crate) struct Moves<'a, W = u64> {
    program: &'a Program<W>,
    actions: &'a [Action<W>],
    steps: Vec<Step<'a, W>>,
}

impl<'a, W: Packed> Moves<'a, W> {
    pub(crate) fn new(program: &'a Program<W>, actions: &'a [Action<W>]) -> Self {
        Self {
            program,
            actions,
            steps: mask::prepare(actions, &[]),
        }
    }

    /// The state move `at` takes `row` to, when there is one in the graph.
    fn take(&self, at: usize, row: W) -> Option<W> {
        let word = self.program.word;
        let next = match self.steps.get(at) {
            Some(step) => step.successor(row, word),
            None => match self.actions.get(at) {
                Some(action) => action.successor(row, word),
                None => return Some(row),
            },
        }?;
        self.program.admits(next).then_some(next)
    }

    /// The moves and the stuttering step.
    fn len(&self) -> usize {
        self.actions.len() + 1
    }
}

/// A behavior: a prefix, then a cycle back to the row at `back_to`.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Word<W = u64> {
    pub(crate) rows: Vec<W>,
    pub(crate) back_to: usize,
    pub(crate) stuttering: bool,
}

/// The mark of a vertex not visited yet.
const NEW: u32 = 0;
/// The mark of a vertex of the component under examination.
const INSIDE: u32 = u32::MAX - 1;
/// The mark of a vertex whose component is settled.
const DONE: u32 = u32::MAX;
/// No state.
const NONE: u32 = u32::MAX;
/// The parent mark of a vertex a walk starts from. A walk marks any other
/// vertex with its parent plus [`PARENT`].
const START: u32 = 1;
const PARENT: u32 = 2;

/// Which edges a cycle may take.
#[derive(Clone, Copy)]
struct Allowed<'a> {
    fairness: Option<&'a Fairness>,
    /// The pairs whose persistent condition every edge satisfies.
    persistent: &'a [usize],
}

/// A walk may take every edge.
const EVERY: Allowed<'static> = Allowed {
    fairness: None,
    persistent: &[],
};

/// What a component's edges show.
enum Verdict {
    Unfair,
    Fair,
    /// These pairs neither recur nor persist here.
    Without(Vec<usize>),
}

/// A component with a fair cycle.
struct Found {
    members: Vec<u32>,
    persistent: Vec<usize>,
}

impl Found {
    fn new(members: &[u32], persistent: &[usize], room: &mut Room) -> Result<Self, Error> {
        let mut copy = room.filled(members.len(), NEW)?;
        copy.copy_from_slice(members);
        Ok(Self {
            members: copy,
            persistent: persistent.to_vec(),
        })
    }
}

/// One vertex of the depth-first path.
struct Frame<W> {
    row: W,
    vertex: u32,
    /// The move being followed.
    at: u32,
    /// Its state, while following nodes are left.
    target: u32,
    follow: u16,
    root: bool,
}

/// A decomposition in progress.
#[derive(Default)]
struct Decomposition<W> {
    path: Vec<Frame<W>>,
    /// Vertices left whose component is still open. The last component
    /// returned is the part from `open`.
    stack: Vec<u32>,
    open: usize,
    index: u32,
}

/// A bit per vertex.
struct Bits(Vec<u64>);

impl Bits {
    fn new(count: usize, room: &mut Room) -> Result<Self, Error> {
        room.filled(count.div_ceil(64), 0).map(Self)
    }

    fn has(&self, vertex: u32) -> bool {
        self.0[vertex as usize / 64] >> (vertex % 64) & 1 == 1
    }

    /// Whether `vertex` was absent.
    fn add(&mut self, vertex: u32) -> bool {
        let word = &mut self.0[vertex as usize / 64];
        let mask = 1 << (vertex % 64);
        let absent = *word & mask == 0;
        *word |= mask;
        absent
    }
}

/// The end of a walk: its last edge.
struct Last<W> {
    node: usize,
    row: W,
    at: usize,
}

/// A walk's vertices and, unless its first vertex ends it, its last edge.
struct Walk<W> {
    vertices: Vec<u32>,
    last: Option<Last<W>>,
}

/// What a fair cycle still has to meet.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Goal {
    Recurring(usize),
    Promise(usize),
    Pair(usize),
}

/// The search of one property.
pub(crate) struct Search<'a, W = u64> {
    pub(crate) graph: &'a Graph<W>,
    pub(crate) moves: &'a Moves<'a, W>,
    pub(crate) initial: &'a [u32],
    pub(crate) obligation: &'a Obligation,
    pub(crate) limits: &'a Limits,
    /// How a stop names the property.
    pub(crate) violated: &'a str,
    /// The most states of a counterexample.
    pub(crate) longest: u64,
    pub(crate) ticks: Cell<usize>,
}

/// The product with one component of the tableau.
struct Product<'a, W> {
    search: &'a Search<'a, W>,
    component: &'a Component,
    nodes: u32,
}

impl<W: Packed> Search<'_, W> {
    /// A behavior that violates the property, if the graph has one.
    pub(crate) fn violation(&self, room: &mut Room) -> Result<Option<Word<W>>, Error> {
        for component in &self.obligation.components {
            let product = self.product(component)?;
            let mut marks = room.filled(self.graph.product(product.nodes)?, NEW)?;
            for fairness in &component.alternatives {
                marks.fill(NEW);
                if let Some(found) = product.fair(fairness, &mut marks, room)? {
                    marks.fill(NEW);
                    return match product.word(fairness, &found, &mut marks, room) {
                        // The tables of the search fitted. What does not is
                        // the behavior.
                        Err(error) if error == out_of_memory() => {
                            Err(too_long(self.violated, None, self.longest))
                        }
                        word => word.map(Some),
                    };
                }
            }
            room.free(marks);
        }
        Ok(None)
    }

    /// The shortest path from an initial state to one of `ends`, listed per
    /// component, with the literals of that node true in its last state.
    pub(crate) fn prefix(
        &self,
        ends: &[Vec<usize>],
        room: &mut Room,
    ) -> Result<Option<Vec<W>>, Error> {
        let mut shortest: Option<Vec<W>> = None;
        for (component, ends) in self.obligation.components.iter().zip(ends) {
            if ends.is_empty() {
                continue;
            }
            let product = self.product(component)?;
            let mut marks = room.filled(self.graph.product(product.nodes)?, NEW)?;
            let ends_at = |vertex: u32, row: W| {
                let node = product.node(vertex);
                ends.contains(&node) && self.holds(component.nodes[node].holds, row)
            };
            let walk = product.walk(
                &product.roots(),
                EVERY,
                None,
                &|vertex, row| ends_at(vertex, row),
                &|_, vertex, row| ends_at(vertex, row),
                &mut marks,
                room,
            )?;
            room.free(marks);
            if let Some(walk) = walk
                && shortest
                    .as_ref()
                    .is_none_or(|rows| walk.vertices.len() < rows.len())
            {
                shortest = Some(product.rows(&walk.vertices)?);
            }
        }
        if let Some(rows) = &shortest {
            fits(self.violated, rows.len(), self.longest)?;
        }
        Ok(shortest)
    }

    fn product<'a>(&'a self, component: &'a Component) -> Result<Product<'a, W>, Error> {
        let nodes = u16::try_from(component.nodes.len())
            .map_err(|_| Error::refusal("a temporal tableau of more than 65535 nodes"))?;
        Ok(Product {
            search: self,
            component,
            nodes: u32::from(nodes),
        })
    }

    fn holds(&self, predicate: Edge, row: W) -> bool {
        self.obligation.dag.holds(predicate, row)
    }

    /// Polls the limits on every [`CHUNK`]th call.
    fn tick(&self) -> Result<(), Error> {
        let ticks = self.ticks.get() + 1;
        self.ticks.set(ticks % CHUNK);
        if ticks == CHUNK {
            self.limits.check()?;
        }
        Ok(())
    }
}

impl<W: Packed> Product<'_, W> {
    fn node(&self, vertex: u32) -> usize {
        (vertex % self.nodes) as usize
    }

    fn row(&self, vertex: u32) -> Result<W, Error> {
        self.search.graph.row(vertex / self.nodes)
    }

    fn rows(&self, vertices: &[u32]) -> Result<Vec<W>, Error> {
        vertices.iter().map(|&vertex| self.row(vertex)).collect()
    }

    fn roots(&self) -> Vec<u32> {
        let roots = &self.component.roots;
        self.search
            .initial
            .iter()
            .flat_map(|state| {
                roots
                    .iter()
                    .map(move |&root| state * self.nodes + u32::from(root))
            })
            .collect()
    }

    /// Where move `at` takes `row` from `node`, unless a literal or
    /// `allowed` excludes the edge. The node's state literals hold.
    fn take(&self, node: usize, at: usize, row: W, allowed: Allowed<'_>) -> Option<W> {
        let search = self.search;
        let next = search.moves.take(at, row)?;
        let obligation = search.obligation;
        (search.holds(self.component.nodes[node].steps[at], row)
            && allowed
                .fairness
                .is_none_or(|fairness| search.holds(fairness.always[at], row))
            && allowed
                .persistent
                .iter()
                .all(|&pair| search.holds(obligation.pairs[pair].0[at], row)))
        .then_some(next)
    }

    /// Calls `visit` with each edge out of `vertex` and the row it leads
    /// to, until `visit` returns false.
    fn edges(
        &self,
        vertex: u32,
        row: W,
        allowed: Allowed<'_>,
        mut visit: impl FnMut(usize, W) -> Result<bool, Error>,
    ) -> Result<(), Error> {
        let node = self.node(vertex);
        if !self.search.holds(self.component.nodes[node].holds, row) {
            return Ok(());
        }
        for at in 0..self.search.moves.len() {
            if let Some(next) = self.take(node, at, row, allowed)
                && !visit(at, next)?
            {
                break;
            }
        }
        Ok(())
    }

    /// The first component of the reachable product with a cycle that is
    /// fair in the way `fairness` asks. `marks` are new.
    fn fair(
        &self,
        fairness: &Fairness,
        marks: &mut [u32],
        room: &mut Room,
    ) -> Result<Option<Found>, Error> {
        let whole = Allowed {
            fairness: Some(fairness),
            persistent: &[],
        };
        let roots = self.roots();
        let unrestricted = fairness.always.iter().all(|&e| e == Edge::Const(true));
        if unrestricted {
            // The search itself stays inside the reachable product.
            return self.among(&mut roots.into_iter(), whole, marks, room);
        }
        let reached = self.reachable(&roots, marks.len(), room)?;
        let count = u32::try_from(marks.len()).unwrap_or(u32::MAX);
        let mut starts = (0..count).filter(|&vertex| reached.has(vertex));
        let found = self.among(&mut starts, whole, marks, room);
        room.free(reached.0);
        found
    }

    fn reachable(&self, roots: &[u32], count: usize, room: &mut Room) -> Result<Bits, Error> {
        let mut reached = Bits::new(count, room)?;
        let mut left = Vec::new();
        for &root in roots {
            if reached.add(root) {
                room.push(&mut left, root)?;
            }
        }
        while let Some(vertex) = left.pop() {
            self.search.tick()?;
            let row = self.row(vertex)?;
            let followers = &self.component.nodes[self.node(vertex)].successors;
            self.edges(vertex, row, EVERY, |_, next| {
                let target = self.search.graph.find(next)? * self.nodes;
                for &follower in followers {
                    if reached.add(target + u32::from(follower)) {
                        room.push(&mut left, target + u32::from(follower))?;
                    }
                }
                Ok(true)
            })?;
        }
        room.free(left);
        Ok(reached)
    }

    /// The first fair component among those reached from `starts` over
    /// the edges `allowed`.
    fn among(
        &self,
        starts: &mut dyn Iterator<Item = u32>,
        allowed: Allowed<'_>,
        marks: &mut [u32],
        room: &mut Room,
    ) -> Result<Option<Found>, Error> {
        let mut found = None;
        let mut outer = Decomposition::default();
        while found.is_none() && self.next(&mut outer, starts, allowed, marks, room)? {
            let members = &outer.stack[outer.open..];
            match self.examine(members, allowed, marks)? {
                Verdict::Unfair => {}
                Verdict::Fair => found = Some(Found::new(members, &[], room)?),
                Verdict::Without(pairs) => {
                    found =
                        self.narrowed(Found::new(members, &pairs, room)?, allowed, marks, room)?;
                }
            }
        }
        room.free(outer.path);
        room.free(outer.stack);
        Ok(found)
    }

    /// The first fair component inside `part`, which has none unless its
    /// listed pairs persist. No edge leads from it to an open vertex, so
    /// its marks can serve the inner searches.
    fn narrowed(
        &self,
        part: Found,
        allowed: Allowed<'_>,
        marks: &mut [u32],
        room: &mut Room,
    ) -> Result<Option<Found>, Error> {
        let mut parts = vec![part];
        while let Some(part) = parts.pop() {
            for &member in &part.members {
                marks[member as usize] = NEW;
            }
            let allowed = Allowed {
                persistent: &part.persistent,
                ..allowed
            };
            let mut inner = Decomposition::default();
            let mut starts = part.members.iter().copied();
            while self.next(&mut inner, &mut starts, allowed, marks, room)? {
                let members = &inner.stack[inner.open..];
                match self.examine(members, allowed, marks)? {
                    Verdict::Unfair => {}
                    Verdict::Fair => return Found::new(members, &part.persistent, room).map(Some),
                    Verdict::Without(more) => {
                        let pairs = [part.persistent.as_slice(), &more].concat();
                        parts.push(Found::new(members, &pairs, room)?);
                    }
                }
            }
            room.free(inner.path);
            room.free(inner.stack);
            room.free(part.members);
        }
        Ok(None)
    }

    /// Finds the next component, or returns false when there is none left.
    /// Its members end `run.stack` from `run.open` and are marked
    /// [`INSIDE`] until the next call.
    fn next(
        &self,
        run: &mut Decomposition<W>,
        starts: &mut dyn Iterator<Item = u32>,
        allowed: Allowed<'_>,
        marks: &mut [u32],
        room: &mut Room,
    ) -> Result<bool, Error> {
        let mut starts = starts;
        for member in run.stack.drain(run.open..) {
            marks[member as usize] = DONE;
        }
        loop {
            self.search.tick()?;
            let Some(frame) = run.path.last_mut() else {
                let new = |&vertex: &u32| marks[vertex as usize] == NEW;
                let Some(start) = Iterator::find(&mut starts, new) else {
                    return Ok(false);
                };
                let row = self.row(start)?;
                self.enter(run, start, row, marks, room)?;
                continue;
            };
            let vertex = frame.vertex as usize;
            if let Some(target) = self.advance(frame, allowed)? {
                let mark = marks[target as usize];
                if mark == NEW {
                    let row = self.row_after(frame)?;
                    self.enter(run, target, row, marks, room)?;
                } else if mark < marks[vertex] {
                    marks[vertex] = mark;
                    frame.root = false;
                }
                continue;
            }
            let closes = frame.root;
            run.path.pop();
            let mark = marks[vertex];
            let mut open = run.stack.len();
            if closes {
                while open > 0 && marks[run.stack[open - 1] as usize] >= mark {
                    open -= 1;
                }
            } else if let Some(parent) = run.path.last_mut()
                && mark < marks[parent.vertex as usize]
            {
                marks[parent.vertex as usize] = mark;
                parent.root = false;
            }
            let vertex = u32::try_from(vertex).unwrap_or(NONE);
            room.push(&mut run.stack, vertex)?;
            if closes {
                run.open = open;
                for &member in &run.stack[open..] {
                    marks[member as usize] = INSIDE;
                    run.index -= 1;
                }
                return Ok(true);
            }
            run.open = run.stack.len();
        }
    }

    fn enter(
        &self,
        run: &mut Decomposition<W>,
        vertex: u32,
        row: W,
        marks: &mut [u32],
        room: &mut Room,
    ) -> Result<(), Error> {
        run.index += 1;
        marks[vertex as usize] = run.index;
        let node = &self.component.nodes[self.node(vertex)];
        let at = if self.search.holds(node.holds, row) {
            0
        } else {
            // No edge leaves a vertex whose literals are false.
            u32::MAX
        };
        room.push(
            &mut run.path,
            Frame {
                row,
                vertex,
                at,
                target: NONE,
                follow: 0,
                root: true,
            },
        )
    }

    /// The next vertex an edge of `frame` leads to.
    fn advance(&self, frame: &mut Frame<W>, allowed: Allowed<'_>) -> Result<Option<u32>, Error> {
        let node = self.node(frame.vertex);
        let followers = &self.component.nodes[node].successors;
        loop {
            if frame.target != NONE {
                if let Some(&follower) = followers.get(usize::from(frame.follow)) {
                    frame.follow += 1;
                    return Ok(Some(frame.target * self.nodes + u32::from(follower)));
                }
                frame.target = NONE;
                frame.follow = 0;
                frame.at += 1;
            }
            let at = frame.at as usize;
            if at >= self.search.moves.len() {
                return Ok(None);
            }
            match self.take(node, at, frame.row, allowed) {
                Some(next) => frame.target = self.search.graph.find(next)?,
                None => frame.at += 1,
            }
        }
    }

    /// The row of the vertex [`Self::advance`] just returned.
    fn row_after(&self, frame: &Frame<W>) -> Result<W, Error> {
        self.search
            .moves
            .take(frame.at as usize, frame.row)
            .ok_or_else(|| Error::Bug("a followed move is not enabled".to_owned()))
    }

    /// Whether some follower of `node` in the state `next` is a member.
    /// `alone` is the row of a component of one vertex.
    fn stays(&self, node: usize, next: W, alone: Option<W>, marks: &[u32]) -> Result<bool, Error> {
        let followers = &self.component.nodes[node].successors;
        if let Some(row) = alone {
            return Ok(next == row && followers.iter().any(|&f| usize::from(f) == node));
        }
        let target = self.search.graph.find(next)? * self.nodes;
        Ok(followers
            .iter()
            .any(|&f| marks[(target + u32::from(f)) as usize] == INSIDE))
    }

    fn examine(
        &self,
        members: &[u32],
        allowed: Allowed<'_>,
        marks: &[u32],
    ) -> Result<Verdict, Error> {
        let search = self.search;
        let pairs = &search.obligation.pairs;
        let mut goals = self.goals(allowed.fairness);
        // For each open pair, whether it recurs and whether it persists.
        let mut open: Vec<(usize, bool, bool)> = (0..pairs.len())
            .filter(|pair| !allowed.persistent.contains(pair))
            .map(|pair| (pair, false, true))
            .collect();
        let mut cyclic = false;
        for &member in members {
            search.tick()?;
            let node = self.node(member);
            let row = self.row(member)?;
            let alone = (members.len() == 1).then_some(row);
            let mut settled = false;
            self.edges(member, row, allowed, |at, next| {
                if !self.stays(node, next, alone, marks)? {
                    return Ok(true);
                }
                cyclic = true;
                goals.retain(|&goal| !self.meets(goal, allowed.fairness, node, row, at));
                for (pair, recurs, persists) in &mut open {
                    let (persistent, recurring) = &pairs[*pair];
                    *recurs = *recurs || search.holds(recurring[at], row);
                    *persists = *persists && search.holds(persistent[at], row);
                }
                settled = goals.is_empty() && open.iter().all(|(_, recurs, _)| *recurs);
                Ok(!settled)
            })?;
            if settled {
                return Ok(Verdict::Fair);
            }
        }
        if !cyclic || !goals.is_empty() {
            return Ok(Verdict::Unfair);
        }
        let without: Vec<usize> = open
            .into_iter()
            .filter(|(_, recurs, persists)| !recurs && !persists)
            .map(|(pair, _, _)| pair)
            .collect();
        Ok(if without.is_empty() {
            Verdict::Fair
        } else {
            Verdict::Without(without)
        })
    }

    fn goals(&self, fairness: Option<&Fairness>) -> Vec<Goal> {
        let recurring = fairness.map_or(0, |fairness| fairness.recurring.len());
        (0..recurring)
            .map(Goal::Recurring)
            .chain((0..self.component.promises).map(Goal::Promise))
            .collect()
    }

    /// Whether the edge `at` from `node` and `row` meets `goal`.
    fn meets(
        &self,
        goal: Goal,
        fairness: Option<&Fairness>,
        node: usize,
        row: W,
        at: usize,
    ) -> bool {
        let search = self.search;
        match goal {
            Goal::Recurring(index) => {
                fairness.is_some_and(|f| search.holds(f.recurring[index][at], row))
            }
            Goal::Promise(index) => self.component.nodes[node].fulfilled[index],
            Goal::Pair(index) => search.holds(search.obligation.pairs[index].1[at], row),
        }
    }

    /// The shortest walk from one of `from` over the edges `allowed`,
    /// inside `within`, to a vertex that `starts` accepts among the first or
    /// an edge that `ends` accepts, given its source and what it leads to.
    /// `marks` are new, and are new again after a walk that is found.
    #[allow(
        clippy::too_many_arguments,
        reason = "one search serves every walk of a counterexample"
    )]
    fn walk(
        &self,
        from: &[u32],
        allowed: Allowed<'_>,
        within: Option<&Bits>,
        starts: &dyn Fn(u32, W) -> bool,
        ends: &dyn Fn(&Last<W>, u32, W) -> bool,
        marks: &mut [u32],
        room: &mut Room,
    ) -> Result<Option<Walk<W>>, Error> {
        let mut queue = Vec::new();
        let mut found = None;
        for &vertex in from {
            if marks[vertex as usize] == NEW {
                marks[vertex as usize] = START;
                room.push(&mut queue, vertex)?;
                if starts(vertex, self.row(vertex)?) {
                    found = Some((vertex, None));
                    break;
                }
            }
        }
        let mut head = 0;
        while found.is_none()
            && let Some(&vertex) = queue.get(head)
        {
            head += 1;
            self.search.tick()?;
            let row = self.row(vertex)?;
            let node = self.node(vertex);
            let followers = &self.component.nodes[node].successors;
            self.edges(vertex, row, allowed, |at, next| {
                let target = self.search.graph.find(next)? * self.nodes;
                let edge = Last { node, row, at };
                for &follower in followers {
                    let target = target + u32::from(follower);
                    if within.is_some_and(|within| !within.has(target)) {
                        continue;
                    }
                    if ends(&edge, target, next) {
                        found = Some((vertex, Some((target, edge))));
                        return Ok(false);
                    }
                    if marks[target as usize] == NEW {
                        marks[target as usize] = vertex + PARENT;
                        room.push(&mut queue, target)?;
                    }
                }
                Ok(true)
            })?;
        }
        let walk = found.map(|(vertex, end)| {
            let mut vertices = Vec::new();
            let mut last = None;
            if let Some((target, edge)) = end {
                vertices.push(target);
                last = Some(edge);
            }
            let mut vertex = vertex;
            vertices.push(vertex);
            while marks[vertex as usize] >= PARENT {
                vertex = marks[vertex as usize] - PARENT;
                vertices.push(vertex);
            }
            vertices.reverse();
            Walk { vertices, last }
        });
        for &vertex in &queue {
            marks[vertex as usize] = NEW;
        }
        room.free(queue);
        Ok(walk)
    }

    /// Whether stuttering forever at `vertex` is fair.
    fn rests(&self, fairness: &Fairness, vertex: u32, row: W) -> bool {
        let node = self.node(vertex);
        let still = self.search.moves.len() - 1;
        let allowed = Allowed {
            fairness: Some(fairness),
            persistent: &[],
        };
        let repeats = |&follower: &u16| usize::from(follower) == node;
        self.component.nodes[node].successors.iter().any(repeats)
            && self.search.holds(self.component.nodes[node].holds, row)
            && self.take(node, still, row, allowed).is_some()
            && self
                .goals(Some(fairness))
                .iter()
                .all(|&goal| self.meets(goal, Some(fairness), node, row, still))
            && self
                .search
                .obligation
                .pairs
                .iter()
                .all(|(persistent, recurring)| {
                    self.search.holds(persistent[still], row)
                        || self.search.holds(recurring[still], row)
                })
    }

    /// The behavior that enters the component `found` as early as possible
    /// and repeats a cycle that meets every goal there, or stutters forever
    /// at a state no farther from the initial ones: the component the search
    /// closes first can be the deepest.
    fn word(
        &self,
        fairness: &Fairness,
        found: &Found,
        marks: &mut [u32],
        room: &mut Room,
    ) -> Result<Word<W>, Error> {
        let missing = || Error::Bug("a fair component without its cycle".to_owned());
        let mut inside = Bits::new(marks.len(), room)?;
        for &member in &found.members {
            inside.add(member);
        }
        let ends = |vertex: u32, row: W| inside.has(vertex) || self.rests(fairness, vertex, row);
        let prefix = self
            .walk(
                &self.roots(),
                EVERY,
                None,
                &ends,
                &|_, vertex, row| ends(vertex, row),
                marks,
                room,
            )?
            .ok_or_else(missing)?
            .vertices;
        fits(self.search.violated, prefix.len(), self.search.longest)?;
        let &entry = prefix.last().ok_or_else(missing)?;
        if self.rests(fairness, entry, self.row(entry)?) {
            return Ok(Word {
                rows: self.rows(&prefix)?,
                back_to: prefix.len() - 1,
                stuttering: true,
            });
        }

        let allowed = Allowed {
            fairness: Some(fairness),
            persistent: &found.persistent,
        };
        let mut goals = self.goals(Some(fairness));
        goals.extend(self.recurring_pairs(found, allowed, &inside)?);
        let mut cycle = vec![entry];
        loop {
            let &at = cycle.last().ok_or_else(missing)?;
            if goals.is_empty() && cycle.len() > 1 && at == entry {
                break;
            }
            let walk = self
                .walk(
                    &[at],
                    allowed,
                    Some(&inside),
                    &|_, _| false,
                    &|edge, target, _| {
                        if goals.is_empty() {
                            target == entry
                        } else {
                            goals.iter().any(|&goal| {
                                self.meets(goal, Some(fairness), edge.node, edge.row, edge.at)
                            })
                        }
                    },
                    marks,
                    room,
                )?
                .ok_or_else(missing)?;
            let edge = walk.last.ok_or_else(missing)?;
            // No earlier edge of a shortest walk meets a goal.
            goals.retain(|&goal| !self.meets(goal, Some(fairness), edge.node, edge.row, edge.at));
            cycle.extend(walk.vertices.into_iter().skip(1));
            let states = prefix.len() + cycle.len() - 2;
            fits(self.search.violated, states, self.search.longest)?;
        }
        cycle.pop();

        let mut rows = self.rows(&prefix)?;
        let entered = rows.pop().ok_or_else(missing)?;
        let back_to = rows.len();
        let mut cycle = self.rows(&cycle)?;
        let stuttering = cycle.iter().all(|&row| row == entered);
        if stuttering {
            cycle.truncate(1);
        }
        rows.append(&mut cycle);
        Ok(Word {
            rows,
            back_to,
            stuttering,
        })
    }

    /// The pairs a cycle through all of `found` has to meet again: those
    /// some edge there recurs for.
    fn recurring_pairs(
        &self,
        found: &Found,
        allowed: Allowed<'_>,
        inside: &Bits,
    ) -> Result<Vec<Goal>, Error> {
        let mut left: Vec<Goal> = (0..self.search.obligation.pairs.len())
            .filter(|pair| !found.persistent.contains(pair))
            .map(Goal::Pair)
            .collect();
        let mut met = Vec::new();
        for &member in &found.members {
            if left.is_empty() {
                break;
            }
            self.search.tick()?;
            let node = self.node(member);
            let row = self.row(member)?;
            let followers = &self.component.nodes[node].successors;
            self.edges(member, row, allowed, |at, next| {
                let target = self.search.graph.find(next)? * self.nodes;
                if followers.iter().any(|&f| inside.has(target + u32::from(f))) {
                    left.retain(|&goal| {
                        let meets = self.meets(goal, allowed.fairness, node, row, at);
                        if meets {
                            met.push(goal);
                        }
                        !meets
                    });
                }
                Ok(!left.is_empty())
            })?;
        }
        Ok(met)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::sync::atomic::AtomicU64;

    use super::super::graph::Reached;
    use super::super::program::Node as Decision;
    use super::super::search::Seen;
    use super::*;

    const BITS: u32 = 3;
    const ROWS: u64 = 1 << BITS;

    /// A linear congruential generator.
    struct Random(u64);

    impl Random {
        fn below(&mut self, limit: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (self.0 >> 33) % limit
        }

        fn chance(&mut self, percent: u64) -> bool {
            self.below(100) < percent
        }

        fn table(&mut self, percent: u64) -> u64 {
            (0..ROWS).fold(0, |table, row| {
                table | u64::from(self.chance(percent)) << row
            })
        }
    }

    /// The predicate that holds on the rows whose bit is set in `table`.
    fn predicate(dag: &mut Dag, table: u64, bits: u32, row: u64) -> Edge {
        let Some(position) = bits.checked_sub(1) else {
            return Edge::Const(table >> row & 1 == 1);
        };
        let low = predicate(dag, table, position, row);
        let high = predicate(dag, table, position, row | 1 << position);
        dag.nodes.push(Decision {
            position,
            low,
            high,
        });
        Edge::Node {
            index: u32::try_from(dag.nodes.len() - 1).unwrap_or(u32::MAX),
            negated: false,
        }
    }

    /// The move from the rows of `guard` to `target`.
    fn action(guard: u64, target: u64) -> Action {
        let mut dag = Dag::default();
        let guard = predicate(&mut dag, guard, BITS, 0);
        Action {
            guard_nodes: dag.nodes.len(),
            dag,
            guard,
            keep: 0,
            set: target,
            copies: Vec::new(),
            compute: Vec::new(),
        }
    }

    /// One random problem, with its predicates as tables of rows.
    struct Case {
        moves: Vec<(u64, u64)>,
        initial: Vec<u64>,
        states: Vec<u64>,
        steps: Vec<Vec<u64>>,
        holds: Vec<u64>,
        successors: Vec<Vec<u16>>,
        fulfilled: Vec<Vec<bool>>,
        roots: Vec<u16>,
        always: Vec<u64>,
        recurring: Vec<Vec<u64>>,
        pairs: Vec<(Vec<u64>, Vec<u64>)>,
    }

    type Vertex = (u64, usize);
    type Labeled = (Vertex, usize, Vertex);

    impl Case {
        fn new(random: &mut Random) -> Self {
            let mut moves = Vec::new();
            for _ in 0..random.below(8) + 2 {
                moves.push((random.table(25), random.below(ROWS)));
            }
            let initial = vec![random.below(ROWS)];
            let mut reached: BTreeSet<u64> = initial.iter().copied().collect();
            loop {
                let next: Vec<u64> = moves
                    .iter()
                    .filter(|(guard, _)| reached.iter().any(|row| guard >> row & 1 == 1))
                    .map(|(_, target)| *target)
                    .filter(|target| !reached.contains(target))
                    .collect();
                if next.is_empty() {
                    break;
                }
                reached.extend(next);
            }
            let edges = moves.len() + 1;
            let nodes = usize::try_from(random.below(3)).unwrap_or(0) + 1;
            let strong = random.below(5);
            let mut per_move =
                |percent| -> Vec<u64> { (0..edges).map(|_| random.table(percent)).collect() };
            let steps = (0..nodes).map(|_| per_move(85)).collect();
            let always = per_move(90);
            let recurring = vec![per_move(20)];
            let pairs = (0..strong).map(|_| (per_move(60), per_move(15))).collect();
            let node = |random: &mut Random| u16::try_from(random.below(nodes as u64)).unwrap_or(0);
            Self {
                moves,
                initial,
                states: reached.into_iter().collect(),
                steps,
                holds: (0..nodes).map(|_| random.table(80)).collect(),
                successors: (0..nodes)
                    .map(|_| {
                        let mut to = vec![node(random), node(random)];
                        to.sort_unstable();
                        to.dedup();
                        to
                    })
                    .collect(),
                fulfilled: (0..nodes).map(|_| vec![random.chance(60)]).collect(),
                roots: vec![node(random)],
                always,
                recurring,
                pairs,
            }
        }

        /// Every edge of the product.
        fn edges(&self) -> Vec<Labeled> {
            let mut edges = Vec::new();
            for &row in &self.states {
                for node in 0..self.holds.len() {
                    if self.holds[node] >> row & 1 == 0 {
                        continue;
                    }
                    for at in 0..=self.moves.len() {
                        let target = match self.moves.get(at) {
                            Some((guard, target)) if guard >> row & 1 == 1 => *target,
                            Some(_) => continue,
                            None => row,
                        };
                        if self.steps[node][at] >> row & 1 == 1 {
                            for &next in &self.successors[node] {
                                edges.push(((row, node), at, (target, usize::from(next))));
                            }
                        }
                    }
                }
            }
            edges
        }

        /// Whether a fair cycle exists, by trying which pairs persist. A
        /// component is the set of vertices that reach each other.
        fn violated(&self) -> bool {
            let reach = |edges: &[Labeled], from: Vertex| {
                let mut reached: BTreeSet<Vertex> = BTreeSet::new();
                let mut left = vec![from];
                while let Some(at) = left.pop() {
                    for (_, _, to) in edges.iter().filter(|(source, _, _)| *source == at) {
                        if reached.insert(*to) {
                            left.push(*to);
                        }
                    }
                }
                reached
            };
            let every = self.edges();
            let mut reachable: BTreeSet<Vertex> = BTreeSet::new();
            for &row in &self.initial {
                for &root in &self.roots {
                    reachable.insert((row, usize::from(root)));
                    reachable.extend(reach(&every, (row, usize::from(root))));
                }
            }
            let on = |table: &[u64], edge: &Labeled| table[edge.1] >> edge.0.0 & 1 == 1;
            (0..1_u32 << self.pairs.len()).any(|persist| {
                let chosen = |pair: usize| persist >> pair & 1 == 1;
                let kept: Vec<Labeled> = every
                    .iter()
                    .filter(|edge| {
                        on(&self.always, edge)
                            && (0..self.pairs.len())
                                .all(|p| !chosen(p) || on(&self.pairs[p].0, edge))
                    })
                    .copied()
                    .collect();
                reachable.iter().any(|&vertex| {
                    let ahead = reach(&kept, vertex);
                    let inside: Vec<Labeled> = kept
                        .iter()
                        .filter(|edge| {
                            (edge.0 == vertex || ahead.contains(&edge.0))
                                && reach(&kept, edge.0).contains(&vertex)
                                && (edge.2 == vertex || reach(&kept, edge.2).contains(&vertex))
                        })
                        .copied()
                        .collect();
                    !inside.is_empty()
                        && self
                            .recurring
                            .iter()
                            .all(|table| inside.iter().any(|edge| on(table, edge)))
                        && inside.iter().any(|edge| self.fulfilled[edge.0.1][0])
                        && (0..self.pairs.len()).all(|p| {
                            chosen(p) || inside.iter().any(|edge| on(&self.pairs[p].1, edge))
                        })
                })
            })
        }

        fn obligation(&self) -> Obligation {
            let mut dag = Dag::default();
            let mut per_move = |tables: &[u64]| -> Vec<Edge> {
                tables
                    .iter()
                    .map(|&table| predicate(&mut dag, table, BITS, 0))
                    .collect()
            };
            let holds = per_move(&self.holds);
            let nodes = holds
                .into_iter()
                .enumerate()
                .map(|(node, holds)| Node {
                    holds,
                    steps: per_move(&self.steps[node]),
                    successors: self.successors[node].clone(),
                    fulfilled: self.fulfilled[node].clone(),
                })
                .collect();
            let component = Component {
                nodes,
                roots: self.roots.clone(),
                promises: 1,
                alternatives: vec![Fairness {
                    always: per_move(&self.always),
                    recurring: self.recurring.iter().map(|table| per_move(table)).collect(),
                }],
            };
            let pairs = self
                .pairs
                .iter()
                .map(|(persistent, recurring)| (per_move(persistent), per_move(recurring)))
                .collect();
            Obligation {
                dag,
                components: vec![component],
                pairs,
            }
        }
    }

    fn program(case: &Case) -> Program {
        Program {
            bits: Vec::new(),
            word: 32,
            fixed: BITS,
            roles: 0,
            lane: 0,
            check_deadlock: false,
            constraint: None,
            escape: Vec::new(),
            initial_generated: 1,
            initials: case.initial.clone(),
            actions: Vec::new(),
            properties: Vec::new(),
            ranks: None,
            membership_bits: ROWS,
            decision_nodes: 0,
        }
    }

    /// The search finds a fair cycle exactly where trying every choice of
    /// persistent pairs does, and each word is a path of the graph.
    #[test]
    fn a_fair_cycle_is_found_exactly_when_there_is_one() -> Result<(), Error> {
        let mut random = Random(1);
        let mut violated = 0;
        for number in 0..3000 {
            let case = Case::new(&mut random);
            let program = program(&case);
            let actions: Vec<Action> = case.moves.iter().map(|&(g, t)| action(g, t)).collect();
            let word = case.states.iter().fold(0, |word, row| word | 1_u64 << row);
            let reached = Reached {
                seen: Seen::Dense(vec![AtomicU64::new(word)]),
                layers: Vec::new(),
            };
            let mut room = Room(1 << 24);
            let graph = Graph::new(reached, &mut room)?;
            let initial = graph.initial(&program)?;
            let obligation = case.obligation();
            let limits = Limits::default();
            let search = Search {
                graph: &graph,
                moves: &Moves::new(&program, &actions),
                initial: &initial,
                obligation: &obligation,
                limits: &limits,
                violated: "property P",
                longest: u64::MAX,
                ticks: Cell::new(0),
            };
            let found = search.violation(&mut room)?;
            assert_eq!(found.is_some(), case.violated(), "case {number}");
            let Some(found) = found else { continue };
            violated += 1;
            assert!(case.initial.contains(&found.rows[0]), "case {number}");
            let steps = found.rows.windows(2).map(|pair| (pair[0], pair[1]));
            let last = found.rows[found.rows.len() - 1];
            for (from, to) in steps.chain([(last, found.rows[found.back_to])]) {
                assert!(
                    from == to
                        || case
                            .moves
                            .iter()
                            .any(|(guard, target)| guard >> from & 1 == 1 && *target == to),
                    "case {number}: {from} to {to}"
                );
            }
        }
        assert!((300..2700).contains(&violated), "{violated}");
        Ok(())
    }
}
