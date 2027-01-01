//! The packed program.
//!
//! A bound model lowered to guarded updates on a
//! machine word. The Python engine emits it as Rust source and compiles it
//! (`packed_codegen.py` filling `packed_worker.rs.in`); the port keeps the
//! same program as data and interprets it in process.
//!
//! A state is a *row*: packed position `i` holds the model bit
//! [`Program::bits`]`[i]`. The positions put the fields outside the symmetry
//! lanes first, then each lane in turn, so a lane is a contiguous run of
//! [`Program::lane`] positions starting at
//! `fixed + lane * index`.
//!
//! Every Boolean function is a [`Dag`]: the complement-edge decision diagram
//! the model's manager holds, copied node for node in the order the Python
//! generator names them (`bdd_0`, `bdd_1`, ...), children first. The
//! generator lowers each action and each invariant over its own nodes; the
//! [`Program::decision_nodes`] total counts them all, duplicates included.
//!
//! Ported from `scripts/symbolic/packed_codegen.py` and the constants of
//! `packed_worker.rs.in`.

use super::word::Packed;

/// An edge of a [`Dag`]: a constant, or a node, possibly complemented.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Edge {
    /// The constant function.
    Const(bool),
    /// Node `index` of the diagram, negated when `negated`.
    Node {
        /// The node's position in [`Dag::nodes`].
        index: u32,
        /// Whether the edge complements the node.
        negated: bool,
    },
}

/// A decision on one packed position: `high` when the bit is set, else
/// `low`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Node {
    /// The packed position the node reads.
    pub position: u32,
    /// The function when the bit is clear.
    pub low: Edge,
    /// The function when the bit is set.
    pub high: Edge,
}

/// The decision nodes one action or one invariant is lowered to, children
/// before their parents.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Dag {
    /// The nodes, in the order the generator names them.
    pub nodes: Vec<Node>,
}

impl Dag {
    /// The value of `edge` on `row`: a walk from the edge down to a
    /// constant, at most one node per packed position.
    ///
    /// ```
    /// use dive_symbolic::packed::program::{Dag, Edge, Node};
    ///
    /// // bit 2 and not bit 0
    /// let dag = Dag {
    ///     nodes: vec![
    ///         Node { position: 0, low: Edge::Const(false), high: Edge::Const(true) },
    ///         Node {
    ///             position: 2,
    ///             low: Edge::Const(false),
    ///             high: Edge::Node { index: 0, negated: true },
    ///         },
    ///     ],
    /// };
    /// let root = Edge::Node { index: 1, negated: false };
    /// assert!(dag.holds(root, 0b100_u64));
    /// assert!(!dag.holds(root, 0b101_u64));
    /// assert!(!dag.holds(root, 0b000_u64));
    /// ```
    #[must_use]
    pub fn holds<W: Packed>(&self, edge: Edge, row: W) -> bool {
        let mut edge = edge;
        let mut flip = false;
        loop {
            match edge {
                Edge::Const(value) => return value != flip,
                Edge::Node { index, negated } => {
                    flip ^= negated;
                    let Some(node) = usize::try_from(index)
                        .ok()
                        .and_then(|index| self.nodes.get(index))
                    else {
                        // The lowering only builds edges to earlier nodes.
                        return flip;
                    };
                    edge = if row.has(node.position) {
                        node.high
                    } else {
                        node.low
                    };
                }
            }
        }
    }
}

/// One action witness: a guard and a deterministic update of the row.
///
/// The successor of `row` is
/// `row & keep | set | copies | compute`, where each copy moves the bits of
/// `row & mask` up by `shift` positions, rotating within the word, and each
/// computed bit is the value of its function on `row`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action<W = u64> {
    /// The nodes of the guard and of the computed bits, shared between them.
    pub dag: Dag,
    /// How many of `dag`'s nodes the guard created: the generator evaluates
    /// those before the guard and the rest only when it holds.
    pub guard_nodes: usize,
    /// When the action is enabled.
    pub guard: Edge,
    /// The positions the action does not write.
    pub keep: W,
    /// The positions the action sets.
    pub set: W,
    /// Positions copied from other positions: the left rotation and the
    /// source positions, by increasing rotation.
    pub copies: Vec<(u32, W)>,
    /// Positions computed by a function of the row: the target position
    /// and the function, in the string order of the model bits' names.
    pub compute: Vec<(u32, Edge)>,
}

impl<W: Packed> Action<W> {
    /// The successor of `row` under this action, or none when the guard
    /// does not hold. `word` is [`Program::word`].
    ///
    /// ```
    /// use dive_symbolic::packed::program::{Action, Dag, Edge};
    ///
    /// // Copy position 0 into position 1 and set position 2.
    /// let action: Action = Action {
    ///     dag: Dag::default(),
    ///     guard_nodes: 0,
    ///     guard: Edge::Const(true),
    ///     keep: 0xffff_fff9,
    ///     set: 0b100,
    ///     copies: vec![(1, 0b1)],
    ///     compute: Vec::new(),
    /// };
    /// assert_eq!(action.successor(0b001, 32), Some(0b111));
    /// assert_eq!(action.successor(0b010, 32), Some(0b100));
    /// ```
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "called for every action on every row; a call costs a third of a search"
    )]
    #[inline(always)]
    pub fn successor(&self, row: W, word: u32) -> Option<W> {
        if !self.dag.holds(self.guard, row) {
            return None;
        }
        let mut next = row & self.keep | self.set;
        for &(shift, mask) in &self.copies {
            next |= (row & mask).rotated(shift, word);
        }
        for &(position, function) in &self.compute {
            if self.dag.holds(function, row) {
                next |= W::bit(position);
            }
        }
        Some(next)
    }
}

/// `value.rotate_left(shift)` on a word of `word` bits (32 or 64), for a
/// value that fits the word.
#[must_use]
pub fn rotate_left(value: u64, shift: u32, word: u32) -> u64 {
    if word >= 64 {
        return value.rotate_left(shift);
    }
    let mask = (1_u64 << word) - 1;
    let shift = shift % word;
    let value = value & mask;
    if shift == 0 {
        value
    } else {
        (value << shift | value >> (word - shift)) & mask
    }
}

/// A checked invariant: one the generator did not prove identically true.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Property {
    /// The invariant's position in the model's `properties`, which is how a
    /// search reports it.
    pub index: usize,
    /// The nodes of the invariant.
    pub dag: Dag,
    /// The invariant.
    pub holds: Edge,
}

/// The dense orbit ranks of a program on a 64-bit word: the exact rank of
/// each sorted lane combination, over the values the invariants allow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ranks {
    /// The rank of each value of the fixed fields, by the value read as an
    /// integer; [`INVALID`] for a value no invariant-satisfying state has.
    pub fixed: Vec<u16>,
    /// The ordinal of each value of one lane, the same way.
    pub lane: Vec<u16>,
    /// The number of valid fixed values (`FIXED_SPACE`).
    pub fixed_space: u64,
    /// The number of valid lane values (`LANE_RANGE`).
    pub lane_range: u64,
    /// `colex[i][r]`: the colexicographic weight of ordinal `r` in sorted
    /// lane slot `i`, `C(r + i, i + 1)`.
    pub colex: Vec<Vec<u64>>,
}

/// The table entry of a value no invariant-satisfying state has.
pub const INVALID: u16 = u16::MAX;

/// Rows that take an assignment outside the layout: those where the guard of
/// the assignment holds, if one is kept apart, and one of `outside`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Escape {
    /// The nodes and root of the guard.
    pub guard: Option<(Dag, Edge)>,
    /// The nodes and roots of the states whose value has no code.
    pub outside: Vec<(Dag, Edge)>,
}

/// A lowered model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program<W = u64> {
    /// The model bit at each packed position.
    pub bits: Vec<crate::bdd::Bit>,
    /// The machine word: 32 bits for up to 32 positions, else those of `W`.
    pub word: u32,
    /// The positions before the first symmetry lane.
    pub fixed: u32,
    /// The number of symmetry lanes.
    pub roles: usize,
    /// The positions of one lane.
    pub lane: u32,
    /// Whether a state without successors is a deadlock.
    pub check_deadlock: bool,
    /// The nodes and root of the conjoined `CONSTRAINT`s, when a state can
    /// fail them.
    pub constraint: Option<(Dag, Edge)>,
    /// The rows that take an assignment outside the layout, as
    /// [`Program::leaves`] reads them: those where one of these holds.
    pub escape: Vec<Escape>,
    /// Enabled `Init` witnesses, before duplicate elimination.
    pub initial_generated: u64,
    /// The initial rows, ascending.
    pub initials: Vec<W>,
    /// One entry per action witness, a merged action repeated by its
    /// multiplicity, in the model's order.
    pub actions: Vec<Action<W>>,
    /// The checked invariants, in configured order.
    pub properties: Vec<Property>,
    /// The orbit ranks, on a 64-bit word.
    pub ranks: Option<Ranks>,
    /// The size of the exact membership bitset: the orbit capacity on a
    /// 64-bit word, else one bit per row.
    /// 0 for a wide program without orbits, whose search keeps the rows.
    pub membership_bits: u64,
    /// The decision nodes the generator emitted.
    pub decision_nodes: usize,
}

impl<W: Packed> Program<W> {
    /// The number of state bits.
    #[must_use]
    pub fn width(&self) -> u32 {
        u32::try_from(self.bits.len()).unwrap_or(u32::MAX)
    }

    /// Whether states are identified by their orbit rank.
    #[must_use]
    pub const fn ranked(&self) -> bool {
        self.ranks.is_some()
    }

    /// Whether an action of `row` assigns a value the layout does not hold,
    /// which makes the successors of `row` incomplete.
    #[must_use]
    pub fn leaves(&self, row: W) -> bool {
        self.escape.iter().any(|escape| {
            let holds = |(dag, holds): &(Dag, Edge)| dag.holds(*holds, row);
            escape.guard.as_ref().is_none_or(holds) && escape.outside.iter().any(holds)
        })
    }

    /// Whether `row` satisfies every `CONSTRAINT`. A search checks the
    /// invariants of a row that does not, and neither counts nor expands it.
    #[must_use]
    pub fn admits(&self, row: W) -> bool {
        self.constraint
            .as_ref()
            .is_none_or(|(dag, holds)| dag.holds(*holds, row))
    }

    /// The first checked invariant `row` violates, as its index in the
    /// model's `properties` (the worker's `failed_property`).
    #[must_use]
    pub fn failed_property(&self, row: W) -> Option<usize> {
        self.properties
            .iter()
            .find(|property| !property.dag.holds(property.holds, row))
            .map(|property| property.index)
    }

    /// Calls `emit` with the successor of `row` under each enabled action,
    /// in action order (the worker's `successors`).
    pub fn successors(&self, row: W, mut emit: impl FnMut(W)) {
        for action in &self.actions {
            if let Some(next) = action.successor(row, self.word) {
                emit(next);
            }
        }
    }

    /// The metadata the Python generator reports, as `(key, value)` pairs in
    /// its order: width, membership bits, symmetry lanes, decision nodes and
    /// actions.
    #[must_use]
    pub fn metadata(&self) -> [(&'static str, u64); 5] {
        let count = |n: usize| u64::try_from(n).unwrap_or(u64::MAX);
        [
            ("width", u64::from(self.width())),
            ("membership_bits", self.membership_bits),
            ("symmetry_lanes", count(self.roles)),
            ("decision_nodes", count(self.decision_nodes)),
            ("actions", count(self.actions.len())),
        ]
    }
}
