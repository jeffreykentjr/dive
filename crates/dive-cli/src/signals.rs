//! SIGINT, SIGTERM and SIGHUP to the cancel flag of an in-process check, so
//! that an interrupted check reports `stopped`, or for a symbolic strategy
//! its `interrupted` row, and exits 5, as a spent `--time-limit` does.
//!
//! The handlers are installed once, by the first check that asks for the
//! flag; other commands keep the default actions. The first signal sets the
//! flag and the check stops at its next poll. A second signal of the same
//! kind takes the default action, so a check that does not stop can still
//! be ended.

use std::sync::atomic::AtomicBool;
use std::sync::{Arc, OnceLock};

/// The signals that cancel a check.
#[cfg(unix)]
const WATCHED: [i32; 3] = [
    signal_hook::consts::SIGINT,
    signal_hook::consts::SIGTERM,
    signal_hook::consts::SIGHUP,
];

/// The process's cancel flag, with the handlers that set it. A signal
/// whose handler cannot be registered keeps its default action.
pub(crate) fn flag() -> Arc<AtomicBool> {
    static FLAG: OnceLock<Arc<AtomicBool>> = OnceLock::new();
    Arc::clone(FLAG.get_or_init(|| {
        let flag = Arc::new(AtomicBool::new(false));
        #[cfg(unix)]
        for signal in WATCHED {
            // Registered first, so it sees the flag as the previous signal
            // left it: the second signal ends the process.
            if signal_hook::flag::register_conditional_default(signal, Arc::clone(&flag)).is_ok() {
                let _ = signal_hook::flag::register(signal, Arc::clone(&flag));
            }
        }
        flag
    }))
}

#[cfg(all(test, unix))]
mod tests {
    use std::sync::atomic::Ordering;

    #[test]
    fn a_signal_sets_the_flag() -> std::io::Result<()> {
        let flag = super::flag();
        assert!(!flag.load(Ordering::SeqCst));
        signal_hook::low_level::raise(signal_hook::consts::SIGHUP)?;
        assert!(flag.load(Ordering::SeqCst));
        assert!(super::flag().load(Ordering::SeqCst));
        Ok(())
    }
}
