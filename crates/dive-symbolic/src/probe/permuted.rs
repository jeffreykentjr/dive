//! Probe events of value-permutation symmetry.
//!
//! [`permutations`] is called by
//! [`symmetry::permuted::bind`](crate::symmetry::permuted::bind) once the
//! model is bound, after [`bind::bound`](crate::bind::bound) has reported its
//! effects and partitions, where the Python probe
//! (`Stream.bound`) emitted them. The
//! protocol is described in [`crate::probe`].

use crate::bdd::Manager;
use crate::error::Error;
use crate::model::Bits;
use crate::ordered::OrderedMap;
use crate::probe::{Probe, encode};
use crate::pyjson::Json;
use crate::report::Row;

/// The stages only this area emits, in rank order
/// ([`ORDER`](crate::probe::ORDER)).
pub const STAGES: &[&str] = &["permutations"];

/// `permutations[i]`: one event per element of the group, in sorted order:
/// the image of each atom index and the bit map of the permutation (each
/// renamed coordinate with its function of the original state).
///
/// # Errors
///
/// A stop.
pub fn permutations(
    manager: &mut Manager,
    probe: &mut dyn Probe,
    group: &OrderedMap<Vec<usize>, Bits>,
) -> Result<(), Error> {
    if !probe.enabled() {
        return Ok(());
    }
    for (permutation, rename) in group.iter() {
        let rename = encode::update(manager, probe, rename)?;
        let mut fields = Row::new();
        fields
            .insert(
                "permutation",
                Json::Array(permutation.iter().map(|&i| Json::from(i)).collect()),
            )
            .insert("rename", rename);
        probe.event("permutations", &fields);
    }
    Ok(())
}
