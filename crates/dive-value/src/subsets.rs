//! The subsets of one size, as positions in a list.

/// The most elements that the listed subsets of one size hold together.
pub const MAX_SIZED_SUBSET_ELEMENTS: u64 = 1 << 24;

/// The number of subsets of `k` of `n` elements, or `None` when they hold more
/// than [`MAX_SIZED_SUBSET_ELEMENTS`] together.
///
/// ```
/// use dive_value::sized_subset_count;
/// assert_eq!(sized_subset_count(5, 2), Some(10));
/// assert_eq!(sized_subset_count(5, 0), Some(1));
/// assert_eq!(sized_subset_count(5, 6), Some(0));
/// assert_eq!(sized_subset_count(100, 50), None);
/// assert_eq!(sized_subset_count(1_000_000, 1_000_000), Some(1));
/// // A million subsets, each of almost a million elements.
/// assert_eq!(sized_subset_count(1_000_000, 999_999), None);
/// ```
#[must_use]
pub fn sized_subset_count(n: usize, k: usize) -> Option<u64> {
    if k > n {
        return Some(0);
    }
    let most = u128::from(MAX_SIZED_SUBSET_ELEMENTS) / k.max(1) as u128;
    let mut count: u128 = 1;
    for i in 1..=k.min(n - k) {
        // The product of `i` consecutive integers is divisible by `i!`.
        count = count * (n - i + 1) as u128 / i as u128;
        if count > most {
            return None;
        }
    }
    u64::try_from(count).ok()
}

/// Moves `at`, `k` increasing positions below `n`, to the next ones in
/// lexicographic order. `false` after the last.
///
/// ```
/// let mut at = [0, 1];
/// let mut all = vec![at];
/// while dive_value::next_sized_subset(&mut at, 3) {
///     all.push(at);
/// }
/// assert_eq!(all, [[0, 1], [0, 2], [1, 2]]);
/// ```
pub fn next_sized_subset(at: &mut [usize], n: usize) -> bool {
    let k = at.len();
    let Some(i) = (0..k).rev().find(|&i| at[i] + k - i < n) else {
        return false;
    };
    at[i] += 1;
    for j in i + 1..k {
        at[j] = at[j - 1] + 1;
    }
    true
}
