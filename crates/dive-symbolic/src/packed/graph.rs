//! The states a packed search reached, numbered.
//!
//! A closed search leaves exactly the states of the graph: those reached
//! that satisfy the constraint. `Graph` gives each a number, so that a
//! later pass can keep an array over them, and turns a number back into its
//! row. A dense search keeps its bitset and adds one 32-bit count per 512
//! bits. A sparse search trades its hash set for the sorted rows. No edge is stored: a pass computes the successors again.

use std::sync::PoisonError;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use super::program::Program;
use super::search::{Seen, out_of_memory};
use super::word::Packed;
use crate::error::{Error, StopReason};
use crate::model::Model;

/// The stop of a graph with too many states to number.
pub const TOO_MANY_VERTICES: &str = "the temporal search exceeds 2^32 product states";

/// The bytes a state of a counterexample takes while it is decoded, replayed
/// and written, and what each field of the layout adds.
const STATE_BYTES: u64 = 2048;
const FIELD_BYTES: u64 = 1024;

/// The most states of a counterexample of `model` that `bytes` hold.
///
/// ```
/// # fn run(model: &dive_symbolic::model::Model) {
/// assert_eq!(dive_symbolic::packed::graph::longest(0, model), 0);
/// # }
/// ```
#[must_use]
pub fn longest(bytes: u64, model: &Model) -> u64 {
    let fields = u64::try_from(model.layout.len()).unwrap_or(u64::MAX);
    bytes
        / fields
            .saturating_mul(FIELD_BYTES)
            .saturating_add(STATE_BYTES)
}

/// Stops a counterexample of `states` states to `violated` when it has more
/// than `most`.
///
/// ```
/// use dive_symbolic::packed::graph::fits;
///
/// assert!(fits("invariant Safe", 2, 2).is_ok());
/// assert!(fits("invariant Safe", 3, 2).is_err());
/// ```
///
/// # Errors
///
/// A stop that names the violation and the limit.
pub fn fits(violated: &str, states: usize, most: u64) -> Result<(), Error> {
    if u64::try_from(states).is_ok_and(|states| states <= most) {
        Ok(())
    } else {
        Err(too_long(violated, Some(states), most))
    }
}

pub(crate) fn too_long(violated: &str, states: Option<usize>, limit: u64) -> Error {
    Error::Stopped(StopReason::LongCounterexample {
        violated: violated.to_owned(),
        states,
        limit,
    })
}

/// The bitset words that share one count.
const BLOCK: usize = 8;

/// What one layer of a search added.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Layer {
    /// States first reached on this layer.
    pub(crate) distinct: u64,
    /// Rows generated to reach it: the expansion of the layer before, or
    /// the `Init` witnesses.
    pub(crate) generated: u128,
}

/// The states and layers of a closed packed search
/// ([`CheckedProgram::search_graph`](super::checked::CheckedProgram::search_graph)).
pub struct Reached<W = u64> {
    pub(super) seen: Seen<W>,
    pub(super) layers: Vec<Layer>,
}

impl<W> std::fmt::Debug for Reached<W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Reached")
            .field("layers", &self.layers.len())
            .finish_non_exhaustive()
    }
}

/// The memory the temporal tables may still take.
#[derive(Debug)]
pub(crate) struct Room(pub(crate) u64);

impl Room {
    fn take(&mut self, items: usize, size: usize) -> Result<(), Error> {
        let bytes = items
            .checked_mul(size)
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(out_of_memory)?;
        self.0 = self.0.checked_sub(bytes).ok_or_else(out_of_memory)?;
        Ok(())
    }

    /// `count` copies of `item`.
    pub(crate) fn filled<T: Copy>(&mut self, count: usize, item: T) -> Result<Vec<T>, Error> {
        self.take(count, size_of::<T>())?;
        let mut items = Vec::new();
        items
            .try_reserve_exact(count)
            .map_err(|_| out_of_memory())?;
        items.resize(count, item);
        Ok(items)
    }

    /// Adds `item`, charging the space `items` grows by.
    pub(crate) fn push<T>(&mut self, items: &mut Vec<T>, item: T) -> Result<(), Error> {
        if items.len() == items.capacity() {
            let more = items.capacity().max(64);
            self.take(more, size_of::<T>())?;
            items.try_reserve_exact(more).map_err(|_| out_of_memory())?;
        }
        items.push(item);
        Ok(())
    }

    /// Returns the space of `items`.
    pub(crate) fn free<T>(&mut self, items: Vec<T>) {
        let bytes = items.capacity().saturating_mul(size_of::<T>());
        self.0 = self
            .0
            .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        drop(items);
    }
}

enum Index<W> {
    Dense {
        words: Vec<AtomicU64>,
        /// The states before each block of [`BLOCK`] words.
        before: Vec<u32>,
    },
    Sorted(Vec<W>),
}

/// The numbered states of a closed search.
pub(crate) struct Graph<W = u64> {
    index: Index<W>,
    states: u32,
    pub(crate) layers: Vec<Layer>,
}

fn too_many() -> Error {
    Error::Stopped(StopReason::Budget(TOO_MANY_VERTICES.to_owned()))
}

impl<W: Packed> Graph<W> {
    pub(crate) fn new(reached: Reached<W>, room: &mut Room) -> Result<Self, Error> {
        let Reached { seen, layers } = reached;
        let (index, states) = match seen {
            Seen::Dense(words) => {
                let mut before = room.filled(words.len().div_ceil(BLOCK), 0_u32)?;
                let mut states = 0_u32;
                for (count, block) in before.iter_mut().zip(words.chunks(BLOCK)) {
                    *count = states;
                    let ones = block.iter().map(|word| word.load(Relaxed).count_ones());
                    states = states.checked_add(ones.sum()).ok_or_else(too_many)?;
                }
                (Index::Dense { words, before }, states)
            }
            Seen::Sparse { shards, rows, .. } => {
                let states = u32::try_from(rows.into_inner()).map_err(|_| too_many())?;
                let mut sorted = Vec::new();
                room.take(states as usize, size_of::<W>())?;
                sorted
                    .try_reserve_exact(states as usize)
                    .map_err(|_| out_of_memory())?;
                // One shard at a time, so that both hold few rows together.
                for shard in shards {
                    sorted.extend(shard.into_inner().unwrap_or_else(PoisonError::into_inner));
                }
                sorted.sort_unstable();
                (Index::Sorted(sorted), states)
            }
        };
        Ok(Self {
            index,
            states,
            layers,
        })
    }

    /// The number of states.
    pub(crate) fn len(&self) -> u32 {
        self.states
    }

    /// The number of product states with `nodes` tableau nodes, leaving
    /// room for the marks of a search.
    pub(crate) fn product(&self, nodes: u32) -> Result<usize, Error> {
        self.states
            .checked_mul(nodes)
            .filter(|&vertices| vertices < u32::MAX - 2)
            .map(|vertices| vertices as usize)
            .ok_or_else(too_many)
    }

    /// The number of the state `row`.
    pub(crate) fn find(&self, row: W) -> Result<u32, Error> {
        let found = match &self.index {
            Index::Dense { words, before } => {
                usize::try_from(row.low() / 64).ok().and_then(|word| {
                    let bits = words.get(word)?.load(Relaxed);
                    let mask = 1_u64 << (row.low() % 64);
                    if bits & mask == 0 {
                        return None;
                    }
                    let block = word / BLOCK;
                    let earlier: u32 = words[block * BLOCK..word]
                        .iter()
                        .map(|word| word.load(Relaxed).count_ones())
                        .sum();
                    Some(before[block] + earlier + (bits & (mask - 1)).count_ones())
                })
            }
            Index::Sorted(rows) => rows
                .binary_search(&row)
                .ok()
                .and_then(|at| u32::try_from(at).ok()),
        };
        found.ok_or_else(|| Error::Bug("a temporal step leaves the reached states".to_owned()))
    }

    /// The row of the state numbered `state`.
    pub(crate) fn row(&self, state: u32) -> Result<W, Error> {
        let missing = || Error::Bug("a state number outside the reached states".to_owned());
        match &self.index {
            Index::Sorted(rows) => rows.get(state as usize).copied().ok_or_else(missing),
            Index::Dense { words, before } => {
                let block = before
                    .partition_point(|&count| count <= state)
                    .checked_sub(1)
                    .ok_or_else(missing)?;
                let mut left = state - before[block];
                for (word, bits) in words.iter().enumerate().skip(block * BLOCK).take(BLOCK) {
                    let mut bits = bits.load(Relaxed);
                    if left >= bits.count_ones() {
                        left -= bits.count_ones();
                        continue;
                    }
                    for _ in 0..left {
                        bits &= bits - 1;
                    }
                    let base = u64::try_from(word).map_err(|_| missing())? * 64;
                    return Ok(W::from_low(base + u64::from(bits.trailing_zeros())));
                }
                Err(missing())
            }
        }
    }

    /// The numbers of the initial states.
    pub(crate) fn initial(&self, program: &Program<W>) -> Result<Vec<u32>, Error> {
        program
            .initials
            .iter()
            .filter(|&&row| program.admits(row))
            .map(|&row| self.find(row))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::sync::Mutex;

    use super::*;

    fn dense(rows: &[u64], bits: usize) -> Reached {
        let words: Vec<AtomicU64> = (0..bits.div_ceil(64)).map(|_| AtomicU64::new(0)).collect();
        for &row in rows {
            words[usize::try_from(row / 64).unwrap_or(usize::MAX)]
                .fetch_or(1 << (row % 64), Relaxed);
        }
        Reached {
            seen: Seen::Dense(words),
            layers: Vec::new(),
        }
    }

    fn sparse(rows: &[u64]) -> Reached {
        let mut shards: Vec<HashSet<u64>> = vec![HashSet::new(); 3];
        for (at, &row) in rows.iter().enumerate() {
            shards[at % 3].insert(row);
        }
        Reached {
            seen: Seen::Sparse {
                shards: shards.into_iter().map(Mutex::new).collect(),
                rows: AtomicU64::new(rows.len() as u64),
                limit: u64::MAX,
            },
            layers: Vec::new(),
        }
    }

    /// Both indexes number the rows in their order and invert the number,
    /// across empty blocks, full words and the last word.
    #[test]
    fn a_number_and_its_row_invert_each_other() -> Result<(), Error> {
        let mut rows: Vec<u64> = (64..128).chain([0, 3, 511, 512, 1600, 2047]).collect();
        rows.sort_unstable();
        for reached in [dense(&rows, 2048), sparse(&rows)] {
            let graph = Graph::new(reached, &mut Room(1 << 20))?;
            assert_eq!(graph.len() as usize, rows.len());
            for (number, &row) in (0_u32..).zip(&rows) {
                assert_eq!(graph.find(row)?, number);
                assert_eq!(graph.row(number)?, row);
            }
            assert!(graph.find(1).is_err());
            assert!(graph.row(graph.len()).is_err());
        }
        Ok(())
    }

    #[test]
    fn the_tables_stop_at_their_memory_share() {
        let rows: Vec<u64> = (0..100).collect();
        let stopped = Graph::new(sparse(&rows), &mut Room(799));
        assert!(matches!(stopped, Err(Error::Stopped(_))));
        assert!(Graph::new(sparse(&rows), &mut Room(800)).is_ok());
        let mut room = Room(63 * 8);
        assert!(room.push(&mut Vec::new(), 1_u64).is_err());
        let mut room = Room(64 * 8);
        let mut items = Vec::new();
        assert!(room.push(&mut items, 1_u64).is_ok());
        assert_eq!(room.0, 0);
        room.free(items);
        assert_eq!(room.0, 64 * 8);
    }
}
