//! The selection `auto` makes, as a question of its own.

use dive_symbolic::SymbolicInput;
use dive_symbolic::limits::on_engine_stack;
pub use dive_symbolic::select::Selection;

use super::budget;
use super::request::{Budget, SelectError};

/// The finite representation `auto` would check `input` with, without
/// checking it. [`Selection::Core`] says no finite representation admits the
/// model; an error says the question could not be answered.
///
/// ```
/// use dive_api::symbolic::{self, Budget, InputFormat, Profile};
///
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let input = symbolic::export(&analysis, "INIT Init\nNEXT Next\n", InputFormat::Safety, Profile::Default)?;
/// let choice = symbolic::select(&input, &Budget::default())?;
/// assert!(matches!(choice, symbolic::Selection::Core { .. }));
/// let mut canceled = Budget::default();
/// canceled.cancel = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(true)));
/// let stopped = symbolic::select(&input, &canceled).err();
/// assert_eq!(
///     stopped.map(|error| (error.status, error.reason)),
///     Some((symbolic::Status::Stopped, "interrupted".to_owned()))
/// );
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// # Errors
///
/// [`SelectError`] when selection is refused, stops or fails before
/// deciding; its status says which.
pub fn select(input: &SymbolicInput, budget: &Budget) -> Result<Selection, SelectError> {
    let mut budget = budget.clone();
    budget.max_memory = budget.max_memory.or_else(budget::default_memory);
    let choose = || {
        let watch = budget::limits(&budget)?.without_large_values();
        let selected = on_engine_stack(|| {
            let limits = watch.limits();
            let admitted =
                dive_symbolic::select::admit(input, limits, budget::bounded(budget.max_memory))?;
            limits.check()?;
            Ok(admitted.selection())
        })
        .and_then(|selected| selected);
        selected.map_err(|error| watch.reason(error))
    };
    choose().map_err(|error| SelectError {
        status: error.status(),
        reason: error.to_string(),
    })
}
