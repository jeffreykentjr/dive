//! The machine words a packed row is held in.
//!
//! A row of at most 63 bits is a `u64`. A wider layout uses a `u128` or a
//! [`Wide`], for which the same search is compiled again, so that a narrow
//! layout does not pay for a wide one.

use std::fmt::Debug;
use std::hash::Hash;
use std::ops::{BitAnd, BitOr, BitOrAssign};

/// A row: a word whose bit `i` is packed position `i`. Rows are ordered as
/// numbers, so the highest position that differs decides.
///
/// ```
/// use dive_symbolic::packed::word::{Packed, Wide};
///
/// fn top<W: Packed>() -> bool {
///     let row = W::bit(W::BITS - 1) | W::bit(0);
///     row > W::bit(W::BITS - 2) && row.has(0) && !row.has(1)
/// }
/// assert!(top::<u64>() && top::<u128>() && top::<Wide>());
/// ```
pub trait Packed:
    Copy
    + Debug
    + Default
    + Ord
    + Hash
    + Send
    + Sync
    + BitAnd<Output = Self>
    + BitOr<Output = Self>
    + BitOrAssign
    + 'static
{
    /// The positions of the word.
    const BITS: u32;

    /// The row of `value`, in the lowest positions.
    fn from_low(value: u64) -> Self;

    /// The lowest 64 positions.
    fn low(self) -> u64;

    /// The row with only `position` set, or an empty one past the word.
    fn bit(position: u32) -> Self;

    /// Whether `position` is set.
    fn has(self, position: u32) -> bool;

    /// The complement.
    #[must_use]
    fn inverse(self) -> Self;

    /// The low `word` positions rotated left by `shift`, for a row that fits
    /// them. `word` is 32 or [`Self::BITS`].
    #[must_use]
    fn rotated(self, shift: u32, word: u32) -> Self;

    /// A hash whose high bits depend on every position.
    fn mixed(self) -> u64;

    /// The lowest `word` positions.
    #[must_use]
    fn ones(word: u32) -> Self {
        (0..word.min(Self::BITS)).fold(Self::default(), |ones, at| ones | Self::bit(at))
    }
}

/// Spreads rows that differ only in high fields.
const SPREAD: u64 = 0x9e37_79b9_7f4a_7c15;

impl Packed for u64 {
    const BITS: u32 = 64;

    fn from_low(value: u64) -> Self {
        value
    }

    fn low(self) -> u64 {
        self
    }

    fn bit(position: u32) -> Self {
        1_u64.checked_shl(position).unwrap_or(0)
    }

    fn has(self, position: u32) -> bool {
        self.checked_shr(position).unwrap_or(0) & 1 == 1
    }

    fn inverse(self) -> Self {
        !self
    }

    fn rotated(self, shift: u32, word: u32) -> Self {
        super::program::rotate_left(self, shift, word)
    }

    fn mixed(self) -> u64 {
        self.wrapping_mul(SPREAD)
    }
}

impl Packed for u128 {
    const BITS: u32 = 128;

    fn from_low(value: u64) -> Self {
        Self::from(value)
    }

    #[allow(
        clippy::cast_possible_truncation,
        reason = "the low half of the word is what is asked for"
    )]
    fn low(self) -> u64 {
        self as u64
    }

    fn bit(position: u32) -> Self {
        1_u128.checked_shl(position).unwrap_or(0)
    }

    fn has(self, position: u32) -> bool {
        self.checked_shr(position).unwrap_or(0) & 1 == 1
    }

    fn inverse(self) -> Self {
        !self
    }

    fn rotated(self, shift: u32, _word: u32) -> Self {
        self.rotate_left(shift)
    }

    fn mixed(self) -> u64 {
        ((self >> 64).low().mixed() ^ self.low()).mixed()
    }
}

/// A word of 512 positions, its highest 64 first, so that rows compare as
/// numbers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Wide([u64; Wide::PARTS]);

impl Wide {
    const PARTS: usize = 8;

    /// The part that holds `position`, and its place there.
    fn place(position: u32) -> Option<(usize, u32)> {
        let from_low = usize::try_from(position / 64).ok()?;
        let part = Self::PARTS.checked_sub(from_low + 1)?;
        Some((part, position % 64))
    }

    fn zip(self, other: Self, join: impl Fn(u64, u64) -> u64) -> Self {
        let mut parts = self.0;
        for (part, &other) in parts.iter_mut().zip(&other.0) {
            *part = join(*part, other);
        }
        Self(parts)
    }
}

impl BitAnd for Wide {
    type Output = Self;

    fn bitand(self, other: Self) -> Self {
        self.zip(other, |a, b| a & b)
    }
}

impl BitOr for Wide {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        self.zip(other, |a, b| a | b)
    }
}

impl BitOrAssign for Wide {
    fn bitor_assign(&mut self, other: Self) {
        *self = *self | other;
    }
}

impl Packed for Wide {
    const BITS: u32 = 512;

    fn from_low(value: u64) -> Self {
        let mut parts = [0; Self::PARTS];
        parts[Self::PARTS - 1] = value;
        Self(parts)
    }

    fn low(self) -> u64 {
        self.0[Self::PARTS - 1]
    }

    fn bit(position: u32) -> Self {
        let mut parts = [0; Self::PARTS];
        if let Some((part, at)) = Self::place(position) {
            parts[part] = 1 << at;
        }
        Self(parts)
    }

    fn has(self, position: u32) -> bool {
        Self::place(position).is_some_and(|(part, at)| self.0[part] >> at & 1 == 1)
    }

    fn inverse(self) -> Self {
        Self(self.0.map(|part| !part))
    }

    fn rotated(self, shift: u32, _word: u32) -> Self {
        let shift = shift % Self::BITS;
        let (whole, rest) = ((shift / 64) as usize, shift % 64);
        let mut parts = [0; Self::PARTS];
        for (at, part) in parts.iter_mut().enumerate() {
            // The highest part is first, so a rotation reads further on.
            let high = self.0[(at + whole) % Self::PARTS];
            let low = self.0[(at + whole + 1) % Self::PARTS];
            *part = if rest == 0 {
                high
            } else {
                high << rest | low >> (64 - rest)
            };
        }
        Self(parts)
    }

    fn mixed(self) -> u64 {
        self.0.iter().fold(0, |hash, &part| (hash ^ part).mixed())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rows with a few positions set, among them the ends of each part.
    fn rows<W: Packed>() -> Vec<(W, Vec<u32>)> {
        let ends = (0..W::BITS / 32).flat_map(|part| [part * 32, part * 32 + 31]);
        let mut sets: Vec<Vec<u32>> = ends.map(|at| vec![at]).collect();
        sets.push(Vec::new());
        sets.push((0..W::BITS).step_by(7).collect());
        sets.push(vec![1, 30, W::BITS / 2, W::BITS - 3]);
        let row = |set: &Vec<u32>| set.iter().fold(W::default(), |row, &at| row | W::bit(at));
        sets.into_iter().map(|set| (row(&set), set)).collect()
    }

    fn agrees<W: Packed>() {
        for (row, set) in rows::<W>() {
            for at in 0..W::BITS + 2 {
                assert_eq!(row.has(at), set.contains(&at), "{row:?} {at}");
                assert_eq!(row.inverse().has(at), at < W::BITS && !set.contains(&at));
            }
            assert_eq!(W::from_low(row.low()), row & W::ones(64));
            for shift in 0..W::BITS {
                let moved = row.rotated(shift, W::BITS);
                let mut expected = W::default();
                for at in &set {
                    expected |= W::bit((at + shift) % W::BITS);
                }
                assert_eq!(moved, expected, "{row:?} by {shift}");
            }
            for (other, others) in rows::<W>() {
                // The highest position in only one of the two decides.
                let only = |a: &[u32], b: &[u32]| {
                    let left = a.iter().filter(|at| !b.contains(at)).max().copied();
                    left.map_or(-1, i64::from)
                };
                let order = only(&set, &others).cmp(&only(&others, &set));
                assert_eq!(row.cmp(&other), order, "{row:?} {other:?}");
            }
        }
        assert_eq!(W::ones(W::BITS), W::default().inverse());
        assert_eq!(W::ones(3), W::from_low(0b111));
    }

    #[test]
    fn every_word_reads_and_moves_its_positions_alike() {
        agrees::<u64>();
        agrees::<u128>();
        agrees::<Wide>();
    }

    /// Rows that differ in one high field fall in different shards.
    #[test]
    fn high_positions_reach_the_top_of_the_hash() {
        fn shards<W: Packed>() -> usize {
            let shard = |at: u32| {
                W::from_low(u64::from(at))
                    .rotated(W::BITS - 8, W::BITS)
                    .mixed()
                    >> 58
            };
            (0..64)
                .map(shard)
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        }
        assert!(shards::<u64>() > 16, "{}", shards::<u64>());
        assert!(shards::<u128>() > 16);
        assert!(shards::<Wide>() > 16);
    }
}
