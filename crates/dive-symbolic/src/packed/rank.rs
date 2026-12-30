//! Orbit ranks of packed states.
//!
//! Under index symmetry a row's lanes are sorted to give the orbit's
//! canonical row. On a 32-bit word the canonical row is also its membership
//! index. On a 64-bit word the index is a dense rank instead: the fixed
//! fields' rank plus [`Ranks::fixed_space`] times the colexicographic rank of
//! the sorted lane ordinals. Only values some state satisfying every
//! configured invariant projects to have a rank; any other row has none.
//!
//! Ported from `scripts/symbolic/packed_codegen.py` (`rank`, `orbit_ranks`)
//! and `identity` of `packed_worker.rs.in`.

use super::program::{INVALID, Program, Ranks};
use super::word::Packed;
use crate::error::Error;

/// The canonical row of `row`'s orbit and its index in the membership
/// bitset, or none when a 64-bit program has no rank for one of its parts
/// (the worker's `identity`).
///
/// ```
/// use dive_symbolic::packed::program::Program;
/// use dive_symbolic::packed::rank::identity;
///
/// let program: Program = Program {
///     bits: Vec::new(),
///     word: 32,
///     fixed: 1,
///     roles: 2,
///     lane: 2,
///     check_deadlock: true, constraint: None, escape: Vec::new(),
///     initial_generated: 1,
///     initials: vec![0],
///     actions: Vec::new(),
///     properties: Vec::new(),
///     ranks: None,
///     membership_bits: 32,
///     decision_nodes: 0,
/// };
/// // Lanes 0b10 and 0b01 after the fixed bit: sorted, 0b01 comes first.
/// assert_eq!(identity(&program, 0b10_01_1), Some((0b10_01_1, 0b10_01_1)));
/// assert_eq!(identity(&program, 0b01_10_1), Some((0b10_01_1, 0b10_01_1)));
/// ```
/// A program with several lanes has a row of at most 64 bits.
#[must_use]
pub fn identity<W: Packed>(program: &Program<W>, row: W) -> Option<(W, W)> {
    if program.roles <= 1 {
        return Some((row, row));
    }
    let row = row.low();
    let (key, rank) = match program.roles {
        2 => ordered::<2, W>(program, row),
        3 => ordered::<3, W>(program, row),
        4 => ordered::<4, W>(program, row),
        5 => ordered::<5, W>(program, row),
        6 => ordered::<6, W>(program, row),
        _ => None,
    }?;
    Some((W::from_low(key), W::from_low(rank)))
}

/// Specialize the sort and both bit shuffles to the number of lanes.
/// In particular a pair only needs a single comparison.
fn ordered<const N: usize, W>(program: &Program<W>, row: u64) -> Option<(u64, u64)> {
    let lane_mask = low_mask(program.lane);
    let mut lanes = [0_u64; N];
    for (index, lane) in lanes.iter_mut().enumerate() {
        *lane = row.checked_shr(lane_shift(program, index)?)? & lane_mask;
    }
    lanes.sort_unstable();
    let mut key = row & low_mask(program.fixed);
    let ranks = program.ranks.as_ref();
    let fixed = match ranks {
        Some(ranks) => rank_of(&ranks.fixed, key)?,
        None => 0,
    };
    let mut orbit = 0_u64;
    for (index, &lane) in lanes.iter().enumerate() {
        if let Some(ranks) = ranks {
            let ordinal = rank_of(&ranks.lane, lane)?;
            let weight = ranks
                .colex
                .get(index)
                .and_then(|row| row.get(usize::try_from(ordinal).ok()?))?;
            orbit = orbit.checked_add(*weight)?;
        }
        key |= lane.checked_shl(lane_shift(program, index)?)?;
    }
    let rank = match ranks {
        Some(ranks) => orbit.checked_mul(ranks.fixed_space)?.checked_add(fixed)?,
        None => key,
    };
    Some((key, rank))
}

/// The worker's error (exit 6, an `error` row) for a reached state that
/// satisfies every invariant and has no orbit rank.
pub const RANK_MISSING: &str =
    "compiled orbit rank is missing for a state satisfying all invariants";

/// The position of lane `index`.
fn lane_shift<W>(program: &Program<W>, index: usize) -> Option<u32> {
    let index = u32::try_from(index).ok()?;
    program.fixed.checked_add(program.lane.checked_mul(index)?)
}

/// The `width` low bits.
fn low_mask(width: u32) -> u64 {
    u64::MAX
        .checked_shr(64_u32.saturating_sub(width))
        .unwrap_or(0)
}

/// The table entry of `value`, or none for [`INVALID`] or a value outside
/// the table.
fn rank_of(table: &[u16], value: u64) -> Option<u64> {
    let entry = *table.get(usize::try_from(value).ok()?)?;
    (entry != INVALID).then_some(u64::from(entry))
}

/// The colexicographic weights of [`Ranks::colex`]: `C(r + i, i + 1)` for
/// slot `i` of `roles` and ordinal `r` below `lane_range`, computed as the
/// worker's constant table is.
///
/// # Errors
///
/// [`Error::Bug`] when a weight exceeds 64 bits, which the capacity limit
/// rules out.
pub fn colex(roles: usize, lane_range: u64) -> Result<Vec<Vec<u64>>, Error> {
    let overflow = || Error::Bug("a colexicographic weight exceeds 64 bits".to_owned());
    let mut table = Vec::with_capacity(roles);
    for index in 0..roles {
        let index = u128::try_from(index).map_err(|_| overflow())?;
        let mut weights = Vec::new();
        for lane in 0..u128::from(lane_range) {
            let mut rank = 1_u128;
            for k in 0..=index {
                rank = rank.checked_mul(lane + index - k).ok_or_else(overflow)? / (k + 1);
            }
            weights.push(u64::try_from(rank).map_err(|_| overflow())?);
        }
        table.push(weights);
    }
    Ok(table)
}

/// `C(n, k)`, or none past 128 bits.
#[must_use]
pub fn binomial(n: u128, k: u128) -> Option<u128> {
    if k > n {
        return Some(0);
    }
    let mut result = 1_u128;
    for i in 0..k {
        result = result.checked_mul(n - i)? / (i + 1);
    }
    Some(result)
}

/// Builds [`Ranks`] from the sorted projected words of the fixed fields and
/// of one lane.
///
/// # Errors
///
/// [`Error::Bug`] for a table wider than 15 bits or a weight past 64 bits,
/// which the generator's limits rule out.
pub fn ranks(
    fixed: u32,
    lane: u32,
    roles: usize,
    fixed_words: &[u64],
    lane_words: &[u64],
) -> Result<Ranks, Error> {
    let fixed_space = u64::try_from(fixed_words.len()).map_err(|_| too_wide())?;
    let lane_range = u64::try_from(lane_words.len()).map_err(|_| too_wide())?;
    Ok(Ranks {
        fixed: table(fixed_words, fixed)?,
        lane: table(lane_words, lane)?,
        fixed_space,
        lane_range,
        colex: colex(roles, lane_range)?,
    })
}

fn too_wide() -> Error {
    Error::Bug("a packed rank table exceeds 15 bits".to_owned())
}

/// The rank of each value of `width` bits: its position among `words`.
fn table(words: &[u64], width: u32) -> Result<Vec<u16>, Error> {
    if width >= 16 {
        return Err(too_wide());
    }
    let mut entries = vec![INVALID; 1 << width];
    for (rank, &word) in words.iter().enumerate() {
        let rank = u16::try_from(rank)
            .ok()
            .filter(|&rank| rank != INVALID)
            .ok_or_else(too_wide)?;
        let entry = usize::try_from(word)
            .ok()
            .and_then(|word| entries.get_mut(word))
            .ok_or_else(too_wide)?;
        *entry = rank;
    }
    Ok(entries)
}
