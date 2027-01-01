//! Read-only algorithms over a stored diagram.
//!
//! A back end exposes its stored diagram through [`Dag`]; the walks here
//! use an explicit stack, so their depth is not limited by the thread stack.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

use num_bigint::BigUint;
use num_traits::One;

use crate::predicate::{PredicateNode, PredicateNodes};
use crate::{BddError, Var};

/// A multiplicative hash for node identifiers, which are already distinct
/// small integers; the default `SipHash` costs more than the walks it serves.
#[derive(Clone, Copy, Default)]
pub(crate) struct IdHasher(u64);

impl Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value)
            .wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .rotate_left(26);
    }
}

pub(crate) type IdMap<K, V> = HashMap<K, V, BuildHasherDefault<IdHasher>>;
type IdSet<K> = HashSet<K, BuildHasherDefault<IdHasher>>;

/// Marks a variable without a position in a variable list.
pub(crate) const ABSENT: u32 = u32::MAX;

/// A stored complement-edge diagram.
pub(crate) trait Dag {
    /// An edge: a node together with a complement bit.
    type Edge: Copy;

    /// A value unique to the edge's node and complement bit.
    fn key(&self, edge: Self::Edge) -> u64;

    /// Whether the edge carries the complement bit.
    fn is_complemented(&self, edge: Self::Edge) -> bool;

    /// The same node without the complement bit.
    fn regular(&self, edge: Self::Edge) -> Self::Edge;

    /// The top variable and the low and high cofactors, or `None` for a
    /// constant. For a regular edge these are the stored children.
    fn expand(&self, edge: Self::Edge) -> Option<(u32, Self::Edge, Self::Edge)>;
}

/// Visit every decision node below `root` once, as a regular edge.
fn for_each_node<D: Dag>(dag: &D, root: D::Edge, mut visit: impl FnMut(u32)) -> usize {
    let mut seen = IdSet::default();
    let mut stack = vec![dag.regular(root)];
    while let Some(edge) = stack.pop() {
        let Some((var, low, high)) = dag.expand(edge) else {
            continue;
        };
        if seen.insert(dag.key(edge)) {
            visit(var);
            stack.push(dag.regular(low));
            stack.push(high);
        }
    }
    seen.len()
}

/// The variables below `root`, in order.
pub(crate) fn support<D: Dag>(dag: &D, root: D::Edge) -> Vec<u32> {
    let mut vars = Vec::new();
    for_each_node(dag, root, |var| vars.push(var));
    vars.sort_unstable();
    vars.dedup();
    vars
}

/// [`dag_size`] up to `limit`: `None` for a larger diagram, of which only
/// that many nodes are read.
pub(crate) fn dag_size_within<D: Dag>(dag: &D, root: D::Edge, limit: usize) -> Option<usize> {
    let mut seen = IdSet::default();
    let mut stack = vec![dag.regular(root)];
    while let Some(edge) = stack.pop() {
        let Some((_, low, high)) = dag.expand(edge) else {
            continue;
        };
        if seen.insert(dag.key(edge)) {
            if seen.len() >= limit {
                return None;
            }
            stack.push(dag.regular(low));
            stack.push(high);
        }
    }
    (limit > 0).then(|| seen.len() + 1)
}

/// The number of nodes below `root`, counting the terminal.
pub(crate) fn dag_size<D: Dag>(dag: &D, root: D::Edge) -> usize {
    for_each_node(dag, root, |_| {}) + 1
}

/// Map each variable to its position in `vars` sorted by level.
pub(crate) fn positions(vars: &[Var], var_count: usize) -> Result<(Vec<u32>, u32), BddError> {
    let mut sorted = vars.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    let mut table = vec![ABSENT; var_count];
    for (position, var) in sorted.iter().enumerate() {
        let slot = usize::try_from(var.index())
            .ok()
            .and_then(|index| table.get_mut(index))
            .ok_or(BddError::UnknownVariable(*var))?;
        *slot = u32::try_from(position).map_err(|_| BddError::TooManyVariables)?;
    }
    let width = u32::try_from(sorted.len()).map_err(|_| BddError::TooManyVariables)?;
    Ok((table, width))
}

/// Map each variable to its index in `bits`.
pub(crate) fn bit_table(bits: &[Var], var_count: usize) -> Result<Vec<u32>, BddError> {
    let mut table = vec![ABSENT; var_count];
    for (bit, var) in bits.iter().enumerate() {
        let slot = usize::try_from(var.index())
            .ok()
            .and_then(|index| table.get_mut(index))
            .ok_or(BddError::UnknownVariable(*var))?;
        *slot = u32::try_from(bit).map_err(|_| BddError::TooManyVariables)?;
    }
    Ok(table)
}

fn position(table: &[u32], var: u32) -> Result<u32, BddError> {
    match usize::try_from(var).ok().and_then(|index| table.get(index)) {
        Some(&position) if position != ABSENT => Ok(position),
        _ => Err(BddError::VariableOutsideDomain(Var::new(var))),
    }
}

/// Count the assignments to the `width` listed variables that satisfy `root`.
///
/// A memo entry counts assignments from its node's position downwards;
/// skipped variables are free.
pub(crate) fn sat_count<D: Dag>(
    dag: &D,
    root: D::Edge,
    table: &[u32],
    width: u32,
) -> Result<BigUint, BddError> {
    let mut memo: IdMap<u64, (u32, BigUint)> = IdMap::default();
    let below = |memo: &IdMap<u64, (u32, BigUint)>, edge: D::Edge, start: u32| {
        let node = dag.regular(edge);
        let (level, count) = if dag.expand(node).is_none() {
            (width, BigUint::one())
        } else {
            let (level, count) = memo.get(&dag.key(node))?;
            (*level, count.clone())
        };
        let count = if dag.is_complemented(edge) {
            (BigUint::one() << (width - level)) - count
        } else {
            count
        };
        Some(count << (level - start))
    };

    let mut stack = vec![dag.regular(root)];
    while let Some(&node) = stack.last() {
        let Some((var, low, high)) = dag.expand(node) else {
            stack.pop();
            continue;
        };
        let key = dag.key(node);
        if memo.contains_key(&key) {
            stack.pop();
            continue;
        }
        let level = position(table, var)?;
        match (below(&memo, low, level + 1), below(&memo, high, level + 1)) {
            (Some(low), Some(high)) => {
                memo.insert(key, (level, low + high));
                stack.pop();
            }
            (low_count, high_count) => {
                if low_count.is_none() {
                    stack.push(dag.regular(low));
                }
                if high_count.is_none() {
                    stack.push(dag.regular(high));
                }
            }
        }
    }
    below(&memo, root, 0).ok_or(BddError::Internal("model count memo incomplete"))
}

/// Write the diagram of `roots` in the order of `induction.encode`: low
/// subtree, high subtree, then the node; references start at 2 and a
/// complement edge is negative.
pub(crate) fn export<D: Dag>(
    dag: &D,
    roots: &[D::Edge],
    table: &[u32],
) -> Result<PredicateNodes, BddError> {
    let mut ids: IdMap<u64, i64> = IdMap::default();
    let mut nodes = Vec::new();
    let reference = |ids: &IdMap<u64, i64>, edge: D::Edge| {
        let node = dag.regular(edge);
        let id = if dag.expand(node).is_none() {
            1
        } else {
            *ids.get(&dag.key(node))?
        };
        Some(if dag.is_complemented(edge) { -id } else { id })
    };

    let mut stack = Vec::new();
    let mut root_refs = Vec::with_capacity(roots.len());
    for &root in roots {
        stack.push((dag.regular(root), 0u8));
        while let Some((node, stage)) = stack.pop() {
            let Some((var, low, high)) = dag.expand(node) else {
                continue;
            };
            if ids.contains_key(&dag.key(node)) {
                continue;
            }
            match stage {
                0 => {
                    stack.push((node, 1));
                    stack.push((dag.regular(low), 0));
                }
                1 => {
                    stack.push((node, 2));
                    stack.push((dag.regular(high), 0));
                }
                _ => {
                    let (Some(low), Some(high)) = (reference(&ids, low), reference(&ids, high))
                    else {
                        return Err(BddError::Internal("export visited a node before its child"));
                    };
                    nodes.push(PredicateNode {
                        bit: position(table, var)?,
                        low,
                        high,
                    });
                    let id = i64::try_from(nodes.len() + 1)
                        .map_err(|_| BddError::Internal("node list too long"))?;
                    ids.insert(dag.key(node), id);
                }
            }
        }
        root_refs
            .push(reference(&ids, root).ok_or(BddError::Internal("export lost a root reference"))?);
    }
    Ok(PredicateNodes {
        nodes,
        roots: root_refs,
    })
}
