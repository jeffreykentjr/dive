//! A bound on the work of evaluating parts of temporal properties.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use dive_eval::{HostControl, Interrupted};
use dive_runtime::budget::EvaluationControl;

/// The work between two calls of [`HostControl::worked`].
const LOOP_STEPS: u64 = 1024;

/// The run's own budget, and the work of one search. It counts what is
/// evaluated, so it is the same on every machine.
#[derive(Debug)]
pub(super) struct Work {
    budget: Arc<EvaluationControl>,
    done: AtomicU64,
    most: u64,
}

impl Work {
    pub(super) fn new(budget: &Arc<EvaluationControl>, most: u64) -> Arc<Self> {
        Arc::new(Self {
            budget: Arc::clone(budget),
            done: AtomicU64::new(0),
            most,
        })
    }

    pub(super) fn add(&self, work: usize) {
        self.done.fetch_add(
            u64::try_from(work).unwrap_or(u64::MAX / 2),
            Ordering::Relaxed,
        );
    }

    pub(super) fn passed(&self) -> bool {
        self.done.load(Ordering::Relaxed) > self.most
    }
}

impl HostControl for Work {
    fn check(&self) -> Result<(), Interrupted> {
        self.budget.check()
    }

    fn worked(&self) -> Result<(), Interrupted> {
        self.budget.check()?;
        self.done.fetch_add(LOOP_STEPS, Ordering::Relaxed);
        if self.passed() {
            Err(Interrupted::new(0))
        } else {
            Ok(())
        }
    }

    fn stopping(&self) -> Result<(), Interrupted> {
        self.worked()
    }
}
