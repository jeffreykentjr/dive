//! Value-permutation symmetry for a packed search.
//!
//! The symbolic binder verifies the full group before lowering. Each
//! element maps state bits to Boolean functions, the same shape as the
//! assignments of an unconditional action. These maps are separate from
//! the transition relation and never counted as successors.

use super::lower::Lowering;
use super::program::{Action, Program};
use super::rank;
use super::word::Packed;
use crate::bdd::Manager;
use crate::error::Error;
use crate::model::Effect;
use crate::symmetry::permuted::Permuted;

/// Compile all nonidentity bit maps, charging the program's node budget.
pub(super) fn compile<W: Packed>(
    lowering: &mut Lowering,
    manager: &mut Manager,
    group: &Permuted,
) -> Result<Vec<Action<W>>, Error> {
    let mut maps = Vec::new();
    let truth = manager.constant(true);
    for renamed in group.permutations().values() {
        if !renamed.is_empty() {
            let effect: Effect = renamed
                .iter()
                .map(|(&bit, root)| (bit, root.clone()))
                .collect();
            maps.push(lowering.action(manager, &truth, &effect)?);
        }
    }
    Ok(maps)
}

/// The smallest packed word in the full orbit, including the input.
/// Every image is computed from the original row. Ordinary index
/// symmetry retains its lane ranking and any projected dense ranks.
pub(super) fn identity<W: Packed>(
    program: &Program<W>,
    maps: &[Action<W>],
    row: W,
) -> Option<(W, W)> {
    if maps.is_empty() {
        return rank::identity(program, row);
    }
    let mut key = row;
    for rename in maps {
        key = key.min(rename.successor(row, program.word)?);
    }
    Some((key, key))
}
