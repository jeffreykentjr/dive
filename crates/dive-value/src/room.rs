//! The memory of one set being enumerated.
//!
//! A limit on the number of elements alone lets a set of large values fill
//! the memory first, and a refused allocation ends the process. [`SetRoom`]
//! asks for memory ahead of the elements. A run with a memory limit lends its
//! limit with [`limit_memory`]; without one, a set may take [`MAX_SET_BYTES`].

use crate::error::{ErrorKind, MEMORY_CAP, Result, ValueError};
use crate::value::Value;
use std::sync::{Arc, PoisonError, RwLock};

/// Whether the process may take this many more bytes.
pub type MemoryLimit = Arc<dyn Fn(u64) -> bool + Send + Sync>;

/// The limits of the runs in this process. Its memory is one, so each holds
/// for every set.
static LIMITS: RwLock<Vec<(u64, MemoryLimit)>> = RwLock::new(Vec::new());

/// Holds a limit of [`limit_memory`] until dropped.
#[derive(Debug)]
#[must_use = "dropping it lifts the limit"]
pub struct MemoryLimitScope(u64);

/// Bounds the memory of the sets this process builds: a set that `allows`
/// refuses is refused by name.
///
/// ```
/// use std::sync::Arc;
/// let scope = dive_value::limit_memory(Arc::new(|bytes| bytes <= 1 << 30));
/// assert_eq!(dive_value::memory_allows(1 << 20), Some(true));
/// assert_eq!(dive_value::memory_allows(2 << 30), Some(false));
/// drop(scope);
/// assert_eq!(dive_value::memory_allows(2 << 30), None);
/// ```
pub fn limit_memory(allows: MemoryLimit) -> MemoryLimitScope {
    let mut limits = LIMITS.write().unwrap_or_else(PoisonError::into_inner);
    let id = limits.last().map_or(0, |(id, _)| id + 1);
    limits.push((id, allows));
    MemoryLimitScope(id)
}

impl Drop for MemoryLimitScope {
    fn drop(&mut self) {
        let mut limits = LIMITS.write().unwrap_or_else(PoisonError::into_inner);
        limits.retain(|(id, _)| *id != self.0);
    }
}

/// Whether the memory limits in force leave `bytes` more; `None` without a
/// limit.
#[must_use]
pub fn memory_allows(bytes: u64) -> Option<bool> {
    let limits = LIMITS.read().unwrap_or_else(PoisonError::into_inner);
    (!limits.is_empty()).then(|| limits.iter().all(|(_, allows)| allows(bytes)))
}

/// Whether a memory limit is in force. Unlike [`memory_allows`], this does not
/// measure the process.
///
/// ```
/// use std::sync::Arc;
/// let scope = dive_value::limit_memory(Arc::new(|_| false));
/// assert!(dive_value::memory_is_limited());
/// drop(scope);
/// assert!(!dive_value::memory_is_limited());
/// ```
#[must_use]
pub fn memory_is_limited() -> bool {
    !LIMITS
        .read()
        .unwrap_or_else(PoisonError::into_inner)
        .is_empty()
}

/// The most memory, about, that the elements of one set may take while it is
/// built in a process without a memory limit ([`limit_memory`]).
pub const MAX_SET_BYTES: u64 = 6 << 30;

/// How every refusal of a set for its memory is worded.
const REFUSALS: [&str; 2] = [
    "a set that takes more memory than the limit leaves",
    "a set too large for the memory limit",
];

/// Whether `message` says that a set was not built for the memory it would
/// take. A larger memory limit can answer the question, so a run that ends
/// for this reason stopped at its limit.
///
/// ```
/// assert!(dive_value::refused_for_memory(
///     "building a set that takes more memory than the limit leaves (--max-memory)"
/// ));
/// assert!(!dive_value::refused_for_memory("building a set of more than 2^24 elements"));
/// ```
#[must_use]
pub fn refused_for_memory(message: &str) -> bool {
    REFUSALS.iter().any(|words| message.contains(words))
}

/// Elements are added before the first request for memory, and between two
/// requests, while they take less than this. A request reads the process's
/// memory and tries an allocation: one for each small set, such as the domain
/// of every function in a large set, costs more than the sets.
const STEP: u64 = 64 << 20;

/// One allocation of this much or more is asked for by itself. A set close to
/// the limit would pass it with a copy of its storage that nobody asked for,
/// and the run would end where the set alone is refused.
pub const LARGE_ALLOCATION: usize = 2 << 20;

/// Memory left for the allocations around the set, which cannot be refused.
const SPARE: u64 = 256 << 20;

/// Counts the elements of a set as they are enumerated, and refuses one that
/// takes too much memory before it runs out.
///
/// ```
/// use dive_value::{SetRoom, Value};
/// let (mut room, mut out) = (SetRoom::default(), Vec::new());
/// for i in 0..3 {
///     room.push(&mut out, Value::Int(i))?;
/// }
/// assert_eq!(out.len(), 3);
/// # Ok::<(), dive_value::ValueError>(())
/// ```
#[derive(Debug)]
pub struct SetRoom {
    bytes: u64,
    asked: u64,
}

impl Default for SetRoom {
    fn default() -> Self {
        Self {
            bytes: 0,
            asked: STEP,
        }
    }
}

impl SetRoom {
    /// Appends `value` to `out`.
    ///
    /// # Errors
    /// dive's enumeration cap ([`ValueError::is_enumeration_cap`]): the
    /// values take more memory than the limit leaves, or the system refuses
    /// it.
    pub fn push(&mut self, out: &mut Vec<Value>, value: Value) -> Result<()> {
        self.bytes += element_bytes(width(&value));
        if self.bytes > self.asked {
            // Close to the limit, less at a time: a set that fits is built.
            let step = [STEP, STEP / 8, STEP / 64]
                .into_iter()
                .find(|&step| require(self.bytes, step).is_ok())
                .ok_or_else(out_of_room)?;
            self.asked = self.bytes + step;
        }
        if out.len() == out.capacity() && !grow(self.bytes, out) {
            return Err(out_of_room());
        }
        out.push(value);
        Ok(())
    }

    /// Checks that `out` can be sorted and copied into its final storage.
    ///
    /// # Errors
    /// As [`SetRoom::push`].
    pub fn finish(out: &[Value]) -> Result<()> {
        let bytes = std::mem::size_of_val(out) as u64;
        if bytes < LARGE_ALLOCATION as u64 {
            return Ok(());
        }
        require(0, bytes + bytes / 2)
    }
}

/// The components a value stores beside itself.
fn width(value: &Value) -> Option<u64> {
    match value {
        Value::Set(s) => Some(s.stored_len() as u64),
        Value::Fcn(f) => Some(f.len() as u64),
        _ => None,
    }
}

/// The memory, about, of a set element with `width` components, or of a
/// scalar.
pub(crate) fn element_bytes(width: Option<u64>) -> u64 {
    const HEADER: u64 = 112;
    let cell = std::mem::size_of::<Value>() as u64;
    cell + width.map_or(0, |n| HEADER.saturating_add(n.saturating_mul(cell)))
}

/// Checks that a set of `built` bytes may take `more`.
fn require(built: u64, more: u64) -> Result<()> {
    let allowed = memory_allows(more).unwrap_or(built <= MAX_SET_BYTES);
    let free = || {
        usize::try_from(more + SPARE).is_ok_and(|n| Vec::<u8>::new().try_reserve_exact(n).is_ok())
    };
    if allowed && free() {
        Ok(())
    } else {
        Err(out_of_room())
    }
}

/// Grows `out`, whose set takes `built` bytes: to twice its capacity, or by
/// an eighth where that is too much. The old storage stays until it is
/// copied, so all of the new one is asked for.
fn grow(built: u64, out: &mut Vec<Value>) -> bool {
    let cell = std::mem::size_of::<Value>();
    let len = out.len();
    [len.max(4), len / 8 + 1].into_iter().any(|more| {
        let bytes = ((len + more) * cell) as u64;
        (bytes < LARGE_ALLOCATION as u64 || require(built, bytes).is_ok())
            && out.try_reserve_exact(more).is_ok()
    })
}

/// Checks that the memory limit leaves `bytes` for storage of a set or a
/// sequence, when they are enough to matter.
///
/// # Errors
/// [`MEMORY_CAP`].
///
/// ```
/// assert!(dive_value::sequence_room(1 << 20).is_ok());
/// ```
pub fn sequence_room(bytes: u64) -> Result<()> {
    if bytes >= LARGE_ALLOCATION as u64 && memory_allows(bytes) == Some(false) {
        return Err(out_of_room());
    }
    Ok(())
}

/// The most bytes of a text. A string of TLC's has at most this many
/// characters.
pub const MAX_TEXT_BYTES: usize = (1 << 31) - 1;

pub(crate) fn long_text() -> ValueError {
    ValueError::new(
        ErrorKind::DiveLimit,
        "a string of more than 2^31 - 1 bytes".to_owned(),
    )
}

/// Checks that a text of `bytes` may be built and kept: what joins it and what
/// stores it each hold a copy.
///
/// # Errors
/// [`MEMORY_CAP`] when the memory limit does not leave that, or, without one,
/// when it is more than a set may take; another refusal for a text longer than
/// any of TLC's ([`MAX_TEXT_BYTES`]).
///
/// ```
/// assert!(dive_value::text_room(1 << 20).is_ok());
/// assert!(dive_value::text_room(1 << 40).is_err());
/// ```
pub fn text_room(bytes: u64) -> Result<()> {
    if bytes < LARGE_ALLOCATION as u64 {
        return Ok(());
    }
    if bytes > MAX_TEXT_BYTES as u64 {
        return Err(long_text());
    }
    let needed = bytes.saturating_mul(2);
    if memory_allows(needed).unwrap_or(needed <= MAX_SET_BYTES) {
        Ok(())
    } else {
        Err(out_of_room())
    }
}

/// Checks that `value` may be written out, with about `each` bytes for each
/// part. A value built from shared parts, as `<<v, v>>` of such a tuple is, is
/// written as 2^n parts, but the parts are counted in one pass over the value.
///
/// # Errors
/// As [`text_room`] for the memory, and for a value nested too deeply.
///
/// ```
/// use dive_value::{Value, written_room};
/// let mut v = Value::Int(1);
/// for _ in 0..10 {
///     v = Value::tuple(vec![v.clone(), v]);
/// }
/// assert!(written_room(&v, 16).is_ok());
/// for _ in 0..50 {
///     v = Value::tuple(vec![v.clone(), v]);
/// }
/// assert!(written_room(&v, 16).is_err());
/// ```
pub fn written_room(value: &Value, each: u64) -> Result<()> {
    let parts = crate::walk::parts(value)?;
    let bytes = u64::try_from(parts)
        .unwrap_or(u64::MAX)
        .saturating_mul(each);
    if bytes < STEP || memory_allows(bytes).unwrap_or(bytes <= MAX_SET_BYTES) {
        Ok(())
    } else {
        Err(out_of_room())
    }
}

pub(crate) fn out_of_room() -> ValueError {
    ValueError::new(ErrorKind::TooLarge, MEMORY_CAP.to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    /// Adds elements that take twice [`STEP`], in a vector that takes less.
    fn fill() -> Result<()> {
        let element = Value::tuple(vec![Value::Int(1); 100]);
        let (mut room, mut out) = (SetRoom::default(), Vec::new());
        (0..2 * STEP / element_bytes(Some(100)))
            .try_for_each(|_| room.push(&mut out, element.clone()))
    }

    // One test: the limits belong to the process.
    #[test]
    fn a_large_set_asks_for_memory_and_a_small_one_does_not() {
        let scope = limit_memory(Arc::new(|bytes| bytes <= STEP / 64));
        assert!(fill().is_ok(), "1 MiB at a time");
        drop(scope);
        let scope = limit_memory(Arc::new(|bytes| bytes < STEP / 64));
        assert!(fill().is_err_and(|e| e.is_memory_cap() && e.is_enumeration_cap()));
        let looser = limit_memory(Arc::new(|_| true));
        assert!(fill().is_err(), "every limit holds");
        drop(scope);
        assert!(fill().is_ok());
        drop(looser);
        assert!(fill().is_ok());

        let asked = Arc::new(AtomicU64::new(0));
        let count = Arc::clone(&asked);
        let scope = limit_memory(Arc::new(move |_| {
            count.fetch_add(1, Ordering::Relaxed);
            true
        }));
        for _ in 0..1000 {
            let (mut room, mut out) = (SetRoom::default(), Vec::new());
            for i in 0..20 {
                assert!(room.push(&mut out, Value::Int(i)).is_ok());
            }
            assert!(SetRoom::finish(&out).is_ok());
        }
        assert_eq!(asked.load(Ordering::Relaxed), 0);
        assert!(fill().is_ok());
        assert!((1..100).contains(&asked.load(Ordering::Relaxed)));
        drop(scope);

        // A vector's new storage is asked for before the set takes a step.
        let most = Arc::new(AtomicU64::new(0));
        let seen = Arc::clone(&most);
        let scope = limit_memory(Arc::new(move |bytes| {
            seen.fetch_max(bytes, Ordering::Relaxed);
            true
        }));
        let (mut room, mut out) = (SetRoom::default(), Vec::new());
        for i in 0..STEP / 2 / element_bytes(None) {
            assert!(
                room.push(&mut out, Value::Int(i64::try_from(i).unwrap_or(0)))
                    .is_ok()
            );
        }
        let stored = (out.capacity() * std::mem::size_of::<Value>()) as u64;
        assert!(stored < STEP);
        assert_eq!(most.load(Ordering::Relaxed), stored);
        assert!(SetRoom::finish(&out).is_ok());
        assert!(most.load(Ordering::Relaxed) > std::mem::size_of_val(&out[..]) as u64);
        drop(scope);
    }
}
