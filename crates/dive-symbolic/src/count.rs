//! Exact counts and content identities of diagrams.
//!
//! A state count is taken over the current-state bits only and is exact at
//! any width. Under index symmetry the distinct and generated counts are
//! orbit counts by Burnside's lemma. A content identity is a hash of a
//! diagram's structure that does not depend on the manager's history;
//! receipts and caches are keyed by it.
//!
//! Each count comes in two forms: one that takes a [`Cx`] and reads the
//! model, for the engine, and one that takes the [`Manager`] and the parts
//! it needs, for hand-written relations and other dialects.
//!
//! Ported from `scripts/symbolic/finite_relation.py` (`state_count`,
//! `counts`) and the identity hashes of `obligation_receipt.py` and
//! `verified_obligations.py`.

use std::collections::HashMap;
use std::fmt::Write as _;

use dive_bdd::BddNode;
use num_bigint::BigUint;
use num_traits::Zero;
use sha2::{Digest, Sha256};

use crate::bdd::{Bdd, Bit, Manager};
use crate::error::Error;
use crate::model::{Counts, Cx};

/// The number of current-state assignments in `root`: the Python engine's
/// `self.state_count(root)` over the model's `variables`.
///
/// # Errors
///
/// [`Error::Bug`] if `root` depends on a next-state bit or on a bit outside
/// the model.
pub fn state_count(cx: &mut Cx<'_>, root: &Bdd) -> Result<BigUint, Error> {
    let bits: Vec<Bit> = cx.model.variables().collect();
    cx.manager.sat_count(root, &bits)
}

/// The number of assignments to `bits` in `root`. Skipped bits are free, a
/// complemented edge counts the rest, and the result is exact at any width.
///
/// # Errors
///
/// [`Error::Bug`] if `root` depends on a variable outside the current-state
/// `bits`.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::{Error, Limits, count};
/// use num_bigint::BigUint;
///
/// # fn main() -> Result<(), Error> {
/// let mut m = Manager::new(&Limits::default())?;
/// let bits: Vec<Bit> = (0..200).map(Bit).collect();
/// let zero: Vec<(Bit, bool)> = bits.iter().map(|&bit| (bit, false)).collect();
/// let origin = m.cube(&zero)?;
/// let rest = m.not(&origin)?;
/// assert_eq!(count::states(&m, &rest, &bits)?, (BigUint::from(1u8) << 200) - 1u8);
/// # Ok(())
/// # }
/// ```
pub fn states(manager: &Manager, root: &Bdd, bits: &[Bit]) -> Result<BigUint, Error> {
    manager.sat_count(root, bits)
}

/// The distinct and generated counts of `states`. Base body of the
/// [`counts`](crate::dialect::Dialect::counts) hook: index-form Burnside over
/// the model's `roles`, with the guards of its merged actions.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a set that is not closed under the
/// symmetry.
pub fn counts(
    cx: &mut Cx<'_>,
    states: &Bdd,
    symmetry: bool,
    initial_generated: &BigUint,
) -> Result<Counts, Error> {
    let bits: Vec<Bit> = cx.model.variables().collect();
    let guards: Vec<&Bdd> = cx
        .model
        .action_effects
        .iter()
        .chain(&cx.model.excluded_effects)
        .map(|(guard, _)| guard)
        .collect();
    orbit_counts(
        cx.manager,
        &bits,
        &cx.model.roles,
        &guards,
        states,
        symmetry,
        initial_generated,
    )
}

/// The distinct and generated counts of `states` over `bits`:
/// `FiniteRelation.counts`.
///
/// `guards` are the enabling conditions of the actions; a state generates
/// one successor per guard it satisfies. With `symmetry`, `roles[t]` lists
/// the bits of permuted index `t` in a common slot order, and both counts
/// are orbit counts: for every permutation of the roles, the states it
/// fixes are those whose swapped slots agree, and Burnside's lemma divides
/// the sums by the number of permutations. Outdegree is invariant under
/// renaming, so the lemma also counts generated states.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] (`incomplete symmetry orbit`) when a sum is
/// not a multiple of the number of permutations.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::{Error, Limits, count};
///
/// # fn main() -> Result<(), Error> {
/// // Two interchangeable flags: {00, 01, 10, 11} has three orbits.
/// let mut m = Manager::new(&Limits::default())?;
/// let bits = [Bit(0), Bit(1)];
/// let roles = [vec![Bit(0)], vec![Bit(1)]];
/// let all = m.constant(true);
/// let counts = count::orbit_counts(&mut m, &bits, &roles, &[], &all, true, &1u8.into())?;
/// assert_eq!(counts.distinct, 3u8.into());
/// assert_eq!(counts.generated, 1u8.into());
/// # Ok(())
/// # }
/// ```
pub fn orbit_counts(
    manager: &mut Manager,
    bits: &[Bit],
    roles: &[Vec<Bit>],
    guards: &[&Bdd],
    states: &Bdd,
    symmetry: bool,
    initial_generated: &BigUint,
) -> Result<Counts, Error> {
    let mut sums = Burnside::default();
    let group_cycles = symmetry
        && (3..=6).contains(&roles.len())
        && roles.windows(2).all(|pair| pair[0].len() == pair[1].len());
    let mut permutation: Vec<usize> = (0..roles.len()).collect();
    loop {
        manager.check()?;
        let copies = if group_cycles {
            cycle_copies(&permutation)
        } else {
            1
        };
        if copies != 0 {
            let mut fixed = manager.constant(true);
            for (t, &u) in permutation.iter().enumerate() {
                if t == u {
                    continue;
                }
                for (&x, &y) in roles[t].iter().zip(&roles[u]) {
                    let (x, y) = (manager.current(x)?, manager.current(y)?);
                    let equal = manager.equiv(&x, &y)?;
                    fixed = manager.and(&fixed, &equal)?;
                }
            }
            let subset = manager.and(states, &fixed)?;
            if copies == 1 {
                sums.add(manager, bits, &subset, guards)?;
            } else {
                let mut one = Burnside::default();
                one.add(manager, bits, &subset, guards)?;
                sums.elements += copies;
                sums.distinct += one.distinct * copies;
                sums.generated += one.generated * copies;
            }
        }
        if !symmetry || !next_permutation(&mut permutation) {
            break;
        }
    }
    sums.finish(initial_generated)
}

/// For equal-width lanes a fixed state assigns the same bits to every
/// member of each cycle. All cyclic orders on those very members give
/// the same fixed set, even for asymmetric states or guards. Starting
/// with the least member, count only the increasing order and give it
/// the (length - 1)! possible arrangements of the other members.
///
/// The caller enumerates permutations of at most six indices.
fn cycle_copies(permutation: &[usize]) -> usize {
    let mut seen = [false; 6];
    let mut copies = 1;
    for first in 0..permutation.len() {
        if seen[first] {
            continue;
        }
        let mut current = first;
        let mut others = 0;
        loop {
            seen[current] = true;
            let next = permutation[current];
            if next == first {
                break;
            }
            if next < current {
                return 0;
            }
            others += 1;
            copies *= others;
            current = next;
        }
    }
    copies
}

/// Steps `items` to the next permutation in lexicographic order, the order
/// of `itertools.permutations`. False after the last one.
fn next_permutation(items: &mut [usize]) -> bool {
    let Some(pivot) = items.windows(2).rposition(|pair| pair[0] < pair[1]) else {
        return false;
    };
    let Some(swap) = items.iter().rposition(|&item| item > items[pivot]) else {
        return false;
    };
    items.swap(pivot, swap);
    items[pivot + 1..].reverse();
    true
}

/// The sums of Burnside's lemma: one [`add`](Self::add) per group element
/// with the states that element fixes, then [`finish`](Self::finish).
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::count::Burnside;
/// use dive_symbolic::{Error, Limits};
///
/// # fn main() -> Result<(), Error> {
/// let mut m = Manager::new(&Limits::default())?;
/// let bits = [Bit(0), Bit(1)];
/// let (x, y) = (m.current(Bit(0))?, m.current(Bit(1))?);
/// let mut sums = Burnside::default();
/// // The identity fixes all four states, the swap those with x = y. Each
/// // state generates one successor per flag that is set.
/// let (all, same) = (m.constant(true), m.equiv(&x, &y)?);
/// sums.add(&mut m, &bits, &all, &[&x, &y])?;
/// sums.add(&mut m, &bits, &same, &[&x, &y])?;
/// let counts = sums.finish(&0u8.into())?;
/// assert_eq!((counts.distinct, counts.generated), (3u8.into(), 3u8.into()));
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Burnside {
    distinct: BigUint,
    generated: BigUint,
    elements: BigUint,
}

impl Burnside {
    /// Adds one group element: `fixed` is the states under count that the
    /// element maps to themselves.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] if `fixed` or a guard depends on a variable
    /// outside the current-state `bits`.
    pub fn add(
        &mut self,
        manager: &mut Manager,
        bits: &[Bit],
        fixed: &Bdd,
        guards: &[&Bdd],
    ) -> Result<(), Error> {
        self.elements += 1u8;
        self.distinct += manager.sat_count(fixed, bits)?;
        for run in guards.chunk_by(|left, right| left == right) {
            manager.check()?;
            let enabled = manager.and(fixed, run[0])?;
            self.generated += manager.sat_count(&enabled, bits)? * run.len();
        }
        Ok(())
    }

    /// The orbit counts, with `initial_generated` added to the generated
    /// one. Without any element both sums are zero and so are the counts.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] (`incomplete symmetry orbit`) when a sum is not a
    /// multiple of the number of elements: the states were not closed under
    /// the group.
    pub fn finish(self, initial_generated: &BigUint) -> Result<Counts, Error> {
        if self.elements.is_zero() {
            return Ok(Counts {
                distinct: self.distinct,
                generated: initial_generated.clone(),
            });
        }
        if !(&self.distinct % &self.elements).is_zero()
            || !(&self.generated % &self.elements).is_zero()
        {
            return Err(Error::Bug("incomplete symmetry orbit".to_owned()));
        }
        Ok(Counts {
            distinct: self.distinct / &self.elements,
            generated: initial_generated + self.generated / &self.elements,
        })
    }
}

/// The content identities of diagrams: SHA-256 over the reduced diagram
/// with its variable names, the same for equal functions in any manager
/// with the same order.
///
/// Call `f` *regular* when it is true where every variable is true. The
/// identity of true is `SHA256("T")`; of a regular `f` with top variable
/// `v`, `SHA256("B" || name(v) || sep || H(f[v:=0]) || H(f[v:=1]))`; of any
/// other `f`, `SHA256("N" || H(NOT f))`. The inner hashes are the raw 32
/// bytes. [`receipt`](Self::receipt) has an empty `sep` and is the identity
/// closure receipts sign; [`cache`](Self::cache) has a
/// zero byte and keys the obligation cache.
///
/// The value remembers every diagram it has hashed and keeps those diagrams
/// alive; [`clear`](Self::clear) or drop it when a batch is done.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::count::Identities;
/// use dive_symbolic::{Error, Limits};
///
/// # fn main() -> Result<(), Error> {
/// let mut m = Manager::new(&Limits::default())?;
/// let mut identities = Identities::receipt();
/// let truth = m.constant(true);
/// assert_eq!(
///     identities.hex(&mut m, &truth)?,
///     "e632b7095b0bf32c260fa4c539e9fd7b852d0de454e9be26f24d0d6f91d069d3"
/// );
/// let x = m.current(Bit(0))?;
/// assert_ne!(identities.hex(&mut m, &x)?, Identities::cache().hex(&mut m, &x)?);
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Debug)]
pub struct Identities {
    separator: bool,
    memo: HashMap<Bdd, [u8; 32]>,
}

impl Identities {
    /// The identity of `obligation_receipt.py`.
    #[must_use]
    pub fn receipt() -> Self {
        Self {
            separator: false,
            memo: HashMap::new(),
        }
    }

    /// The identity of `verified_obligations.boolean_identity`.
    #[must_use]
    pub fn cache() -> Self {
        Self {
            separator: true,
            memo: HashMap::new(),
        }
    }

    /// Forgets every remembered diagram.
    pub fn clear(&mut self) {
        self.memo.clear();
    }

    /// The identity of `root`, as 32 bytes.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a handle of another manager.
    pub fn digest(&mut self, manager: &mut Manager, root: &Bdd) -> Result<[u8; 32], Error> {
        let mut stack = vec![root.clone()];
        while let Some(f) = stack.last().cloned() {
            if self.memo.contains_key(&f) {
                stack.pop();
                continue;
            }
            let mut data = Vec::with_capacity(80);
            let mut missing = Vec::new();
            let mut child = |memo: &HashMap<Bdd, [u8; 32]>, edge: Bdd, data: &mut Vec<u8>| {
                match memo.get(&edge) {
                    Some(known) => data.extend_from_slice(known),
                    None => missing.push(edge),
                }
            };
            if manager.is_complemented(&f)? {
                data.push(b'N');
                child(&self.memo, manager.not(&f)?, &mut data);
            } else {
                match manager.node(&f)? {
                    BddNode::Terminal(_) => data.push(b'T'),
                    BddNode::Inner { var, low, high } => {
                        let name = manager.name(var).ok_or_else(|| {
                            Error::Bug("a diagram reads an unnamed bit".to_owned())
                        })?;
                        data.push(b'B');
                        data.extend_from_slice(name.as_bytes());
                        if self.separator {
                            data.push(0);
                        }
                        child(&self.memo, low, &mut data);
                        child(&self.memo, high, &mut data);
                    }
                }
            }
            if missing.is_empty() {
                self.memo.insert(f, Sha256::digest(&data).into());
                stack.pop();
            } else {
                manager.check()?;
                stack.append(&mut missing);
            }
        }
        self.memo
            .get(root)
            .copied()
            .ok_or_else(|| Error::Bug("a content identity was not computed".to_owned()))
    }

    /// The identity of `root`, as lower-case hex.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a handle of another manager.
    pub fn hex(&mut self, manager: &mut Manager, root: &Bdd) -> Result<String, Error> {
        let digest = self.digest(manager, root)?;
        let mut text = String::with_capacity(64);
        for byte in digest {
            // Writing to a String cannot fail.
            let _ = write!(text, "{byte:02x}");
        }
        Ok(text)
    }
}

/// The content identity of `root`, as lower-case hex: the
/// identity of a Boolean function. A caller with many diagrams keeps one
/// [`Identities::receipt`] instead, which shares their common nodes.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a handle of another manager.
pub fn content_identity(cx: &mut Cx<'_>, root: &Bdd) -> Result<String, Error> {
    Identities::receipt().hex(cx.manager, root)
}

#[cfg(test)]
mod tests {
    use super::{cycle_copies, next_permutation};
    use std::collections::BTreeMap;

    #[test]
    fn one_representative_per_fixed_set_with_exact_multiplicity() {
        for (size, groups) in [(3, 5), (4, 15), (5, 52), (6, 203)] {
            let mut permutation: Vec<usize> = (0..size).collect();
            let mut all = BTreeMap::new();
            let mut weighted = BTreeMap::new();
            loop {
                // Identify each fixed set independently by its truth table
                // over all assignments to one binary lane per role.
                let mut fixed = 0u64;
                for row in 0..(1usize << size) {
                    if permutation
                        .iter()
                        .enumerate()
                        .all(|(i, &j)| (row >> i) & 1 == (row >> j) & 1)
                    {
                        fixed |= 1u64 << row;
                    }
                }
                *all.entry(fixed).or_insert(0usize) += 1;
                let copies = cycle_copies(&permutation);
                if copies > 0 {
                    assert!(weighted.insert(fixed, copies).is_none());
                }
                if !next_permutation(&mut permutation) {
                    break;
                }
            }
            assert_eq!(weighted.len(), groups);
            assert_eq!(weighted, all);
        }
    }
}
