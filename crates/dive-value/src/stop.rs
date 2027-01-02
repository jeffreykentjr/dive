//! A stop inside operations on values that cannot return one.
//!
//! `==`, the order, the hash and the text of a value return no error, and
//! nested values that share their parts can make each of them walk 2^n values.
//! An operation that can return an error runs them as a unit ([`stoppable`]).
//! The walks count their steps ([`tick`]) and, when the unit is to stop, unwind
//! to it. So none of them returns a wrong answer, nothing is kept from a walk
//! cut short, and a sort never sees an order that changes.
//!
//! Outside a unit, and in a build that aborts on a panic, a step does nothing.

use std::cell::{Cell, RefCell};
use std::sync::Arc;

use crate::{ErrorKind, ValueError};

/// Whether the work of a unit is to stop.
pub trait Ask: std::fmt::Debug + Send + Sync {
    /// `true` ends the unit.
    fn stop(&self) -> bool;
    /// The error of an operation of this crate that was such a unit.
    fn error(&self) -> ValueError {
        ValueError::new(ErrorKind::DiveLimit, "stopped".to_owned())
    }
}

/// The steps between two questions.
const STEPS: u32 = 1 << 18;

thread_local! {
    static ASK: RefCell<Option<Arc<dyn Ask>>> = const { RefCell::new(None) };
    static HOSTS: RefCell<Vec<(u64, Arc<dyn Ask>)>> = const { RefCell::new(Vec::new()) };
    static ACTIVE: Cell<bool> = const { Cell::new(false) };
    static LEFT: Cell<u32> = const { Cell::new(STEPS) };
}

/// What a stopped walk unwinds with.
struct Stopped;

/// Puts back the unit around this one.
struct Restore {
    ask: Option<Arc<dyn Ask>>,
    active: bool,
}

impl Drop for Restore {
    fn drop(&mut self) {
        let ask = self.ask.take();
        drop(ASK.with(|slot| slot.replace(ask)));
        ACTIVE.with(|active| active.set(self.active));
    }
}

/// Runs `run`, which must leave nothing half done when it unwinds, as a unit
/// that ends when `ask` says so: `None` then. Inside another unit it is part
/// of that one. Inside an operation that cannot return a stop, and is in no
/// unit, `run` is not interrupted.
///
/// ```
/// use std::sync::Arc;
/// use dive_value::stop::{Ask, stoppable, tick};
/// #[derive(Debug)]
/// struct Now;
/// impl Ask for Now {
///     fn stop(&self) -> bool { true }
/// }
/// let ask: Arc<dyn Ask> = Arc::new(Now);
/// assert_eq!(stoppable(&ask, || 7), Some(7));
/// assert_eq!(stoppable(&ask, || (0..1_000_000).for_each(|_| tick())), None);
/// ```
pub fn stoppable<T>(ask: &Arc<dyn Ask>, run: impl FnOnce() -> T) -> Option<T> {
    if cfg!(not(panic = "unwind"))
        || ACTIVE.with(Cell::get)
        || crate::value::quiet_operation_active()
    {
        return Some(run());
    }
    let restore = Restore {
        ask: ASK.with(|slot| slot.replace(Some(Arc::clone(ask)))),
        active: ACTIVE.with(|active| active.replace(true)),
    };
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
    drop(restore);
    match result {
        Ok(value) => Some(value),
        Err(payload) if payload.is::<Stopped>() => None,
        Err(payload) => std::panic::resume_unwind(payload),
    }
}

/// While it lives, the sort of a large set on this thread asks its host, in a
/// unit or not.
#[must_use]
#[derive(Debug)]
pub struct Host {
    token: u64,
    /// Of this thread.
    _thread: std::marker::PhantomData<*const ()>,
}

/// Makes `ask` the host of this thread until the result is dropped.
///
/// ```
/// use std::sync::Arc;
/// use dive_value::{Ctx, Value, stop::{Ask, host}};
/// #[derive(Debug)]
/// struct Now;
/// impl Ask for Now {
///     fn stop(&self) -> bool { true }
/// }
/// let values = (0..300_000).map(Value::Int).collect();
/// let Value::Set(set) = Value::set_raw(values, Ctx::tlc()) else {
///     unreachable!()
/// };
/// let now = host(Arc::new(Now));
/// assert!(set.elements(Ctx::tlc()).is_err());
/// drop(now);
/// assert!(set.elements(Ctx::tlc()).is_ok());
/// ```
pub fn host(ask: Arc<dyn Ask>) -> Host {
    let token = HOSTS.with(|hosts| {
        let mut hosts = hosts.borrow_mut();
        let token = hosts.last().map_or(0, |(last, _)| last + 1);
        hosts.push((token, ask));
        token
    });
    Host {
        token,
        _thread: std::marker::PhantomData,
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        let ended = HOSTS.with(|hosts| {
            let mut hosts = hosts.borrow_mut();
            let at = hosts.iter().position(|(token, _)| *token == self.token);
            at.map(|at| hosts.remove(at))
        });
        drop(ended);
    }
}

/// Runs `run` as a unit of this thread's host, if it has one.
pub(crate) fn hosted<T>(
    run: impl FnOnce() -> Result<T, crate::ConstructionError>,
) -> Result<T, crate::ConstructionError> {
    let host = HOSTS.with(|hosts| hosts.borrow().last().map(|(_, ask)| Arc::clone(ask)));
    match host {
        Some(ask) => stoppable(&ask, run).ok_or_else(|| ask.error())?,
        None => run(),
    }
}

/// Runs `run`, which may hold state of its own, outside the unit around it.
fn apart<T>(run: impl FnOnce() -> T) -> T {
    if !ACTIVE.with(Cell::get) {
        return run();
    }
    let _restore = Restore {
        ask: ASK.with(|slot| slot.replace(None)),
        active: ACTIVE.with(|active| active.replace(false)),
    };
    run()
}

/// The elements of `source`, or whether it holds `elem`, within the unit
/// around it only when it keeps no state.
pub(crate) fn of_source<T>(
    source: &dyn crate::DeferredSet,
    run: impl FnOnce(&dyn crate::DeferredSet) -> T,
) -> T {
    crate::walk::apart(|| {
        if ACTIVE.with(Cell::get) && source.ask().is_none() {
            apart(|| run(source))
        } else {
            run(source)
        }
    })
}

/// Starts this thread's count of the steps before the next question again.
pub fn restart() {
    LEFT.with(|slot| slot.set(STEPS));
}

/// One step of a walk through a value.
#[inline]
pub fn tick() {
    ticks(1);
}

/// The checkpoint of a walk that has no other: a [`tick`], and go on.
pub(crate) fn counted() -> bool {
    tick();
    true
}

/// `steps` steps at once, for work that reads much in one of them.
#[inline]
pub fn ticks(steps: u32) {
    if ACTIVE.with(Cell::get) {
        step(steps);
    }
}

fn step(steps: u32) {
    let left = LEFT.with(Cell::get).saturating_sub(steps);
    if left > 0 {
        LEFT.with(|slot| slot.set(left));
        return;
    }
    LEFT.with(|slot| slot.set(STEPS));
    let ask = ASK.with(|slot| slot.borrow().clone());
    if ask.is_some_and(|ask| ask.stop()) {
        std::panic::resume_unwind(Box::new(Stopped));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering};

    /// Stops at the question after `0`, and counts the questions.
    #[derive(Debug)]
    struct After(u32, AtomicU32);

    impl Ask for After {
        fn stop(&self) -> bool {
            self.1.fetch_add(1, Ordering::Relaxed) >= self.0
        }
    }

    fn walk(units: u32) {
        (0..units * STEPS).for_each(|_| tick());
    }

    #[test]
    fn a_walk_asks_at_a_fixed_number_of_steps_and_ends_at_the_stop() {
        let after = Arc::new(After(3, AtomicU32::new(0)));
        let ask: Arc<dyn Ask> = after.clone();
        assert_eq!(stoppable(&ask, || walk(100)), None);
        assert_eq!(after.1.load(Ordering::Relaxed), 4);
        // Outside a unit no step asks.
        walk(10);
        assert_eq!(after.1.load(Ordering::Relaxed), 4);
    }

    #[test]
    fn an_inner_unit_ends_the_outer_one_and_work_apart_ends_neither() {
        let ask: Arc<dyn Ask> = Arc::new(After(0, AtomicU32::new(0)));
        let reached = Cell::new(0);
        let outer = stoppable(&ask, || {
            apart(|| walk(4));
            reached.set(1);
            let _ = stoppable(&ask, || walk(4));
            reached.set(2);
        });
        assert_eq!((outer, reached.get()), (None, 1));
        assert!(!ACTIVE.with(Cell::get));
    }

    #[test]
    fn another_panic_passes_through() {
        let ask: Arc<dyn Ask> = Arc::new(After(0, AtomicU32::new(0)));
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            stoppable(&ask, || std::panic::resume_unwind(Box::new(5_u8)))
        }));
        assert!(caught.is_err_and(|payload| payload.is::<u8>()));
        assert!(!ACTIVE.with(Cell::get));
    }
}
