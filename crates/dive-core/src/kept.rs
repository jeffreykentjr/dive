//! The value of a large constant filter, built at the first use that needs
//! the whole set.
//!
//! Every other constant definition is evaluated at start-up. Filtering a
//! domain of more than 2^24 elements there can take most of a run, and the
//! run may need one element of the set or none. Such a definition is left to
//! its uses: `Big # {}` keeps the set when it is small and otherwise only that
//! it is large, and the first question that needs every element builds the
//! set, once for all the workers. A filter whose value cannot be kept is evaluated where it is
//! used, as after a failed start-up evaluation.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use crate::handle::Handle;
use crate::store::Store;

/// How long a worker waits for another one's build between two polls of its
/// budget.
const WAIT: Duration = Duration::from_millis(20);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum State {
    #[default]
    Unbuilt,
    Building,
    /// The value, a handle of the store at this address.
    Built(Handle, usize),
    /// The value cannot be kept.
    Failed,
}

/// The value of one filter, shared by the workers of a run.
#[derive(Debug, Default)]
pub struct Kept {
    state: Mutex<State>,
    changed: Condvar,
    large: AtomicBool,
}

/// What a worker does about a filter it needs.
pub(crate) enum Claim<'a> {
    Value(Handle),
    /// Evaluate it in place.
    InPlace,
    /// Build it.
    Build(Build<'a>),
    /// Another worker builds it: ask again.
    Wait,
}

/// The right to build a filter. Dropped without a value, it leaves the
/// filter to its uses.
pub(crate) struct Build<'a> {
    kept: &'a Kept,
    end: State,
}

fn address(store: &Arc<Store>) -> usize {
    Arc::as_ptr(store).addr()
}

impl Kept {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether the set was seen to have more elements than a question must
    /// go through, and its predicate no error on as many. A question that
    /// one element answers then needs no other.
    pub(crate) fn is_large(&self) -> bool {
        self.large.load(Ordering::Relaxed)
    }

    pub(crate) fn set_large(&self) {
        self.large.store(true, Ordering::Relaxed);
    }

    /// The value, when it is built in `store`.
    #[must_use]
    pub fn value(&self, store: &Arc<Store>) -> Option<Handle> {
        match *self.lock() {
            State::Built(value, at) if at == address(store) => Some(value),
            _ => None,
        }
    }

    pub(crate) fn claim(&self, store: &Arc<Store>) -> Claim<'_> {
        let mut state = self.lock();
        match *state {
            State::Built(value, at) if at == address(store) => Claim::Value(value),
            State::Built(..) | State::Failed => Claim::InPlace,
            State::Building => {
                drop(self.changed.wait_timeout(state, WAIT));
                Claim::Wait
            }
            State::Unbuilt => {
                *state = State::Building;
                Claim::Build(Build {
                    kept: self,
                    end: State::Failed,
                })
            }
        }
    }

    /// The built value, for a copy into another store.
    #[must_use]
    pub fn built(&self) -> Option<Handle> {
        match *self.lock() {
            State::Built(value, _) => Some(value),
            _ => None,
        }
    }

    /// Replaces the built value by its copy in `store`.
    pub fn moved(&self, value: Handle, store: &Arc<Store>) {
        *self.lock() = State::Built(value, address(store));
    }
}

impl Build<'_> {
    pub(crate) fn finish(mut self, value: Handle, store: &Arc<Store>) {
        self.end = State::Built(value, address(store));
    }

    /// The run was stopped: nothing is known about the filter.
    pub(crate) fn stopped(mut self) {
        self.end = State::Unbuilt;
    }
}

impl Drop for Build<'_> {
    fn drop(&mut self) {
        *self.kept.lock() = self.end;
        self.kept.changed.notify_all();
    }
}
