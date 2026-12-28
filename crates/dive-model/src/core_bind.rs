//! Binding for Core under the run's control: an interruption keeps what the
//! caller reports of the stopped start-up.

use std::sync::Arc;

use dive_config::ModelConfig;
use dive_ir::Ir;

use crate::{BindOptions, ControlledBindError, Model, SymmetryLivenessResolution, defer};

/// Why [`bind_for_core`] returned no model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreBindFailure {
    /// The failure or interruption, with the start-up output before it.
    pub error: ControlledBindError,
    /// After an interruption, the symmetry policy of the temporal properties
    /// bound so far; `None` when there are none.
    pub temporal: Option<SymmetryLivenessResolution>,
}

/// Binds a model for Core under `control`: as [`crate::bind_deferring_constants`]
/// with `defer`, and as [`crate::bind`] without.
///
/// `control` is consulted only while something is evaluated, so a model that
/// binds without a long evaluation binds even when the run is already
/// stopped, and the caller can still report what it refuses.
///
/// ```
/// # fn example(ir: std::sync::Arc<dive_ir::Ir>, cfg: &dive_config::ModelConfig,
/// #     control: std::sync::Arc<dyn dive_eval::HostControl>) {
/// let bound = dive_model::bind_for_core(
///     ir, cfg, &dive_model::BindOptions::dive(), true, control);
/// if let Err(failure) = bound {
///     println!("{}", failure.error);
/// }
/// # }
/// ```
///
/// # Errors
/// As [`crate::bind_controlled`].
pub fn bind_for_core(
    ir: Arc<Ir>,
    cfg: &ModelConfig,
    opts: &BindOptions,
    defer: bool,
    control: Arc<dyn dive_eval::HostControl>,
) -> Result<Model, Box<CoreBindFailure>> {
    let failed = |error| {
        Box::new(CoreBindFailure {
            error,
            temporal: None,
        })
    };
    let mut written = None;
    let mut b = crate::binder(
        ir,
        cfg,
        &mut written,
        opts,
        false,
        Some(control),
        false,
        false,
    )
    .map_err(failed)?;
    let result = crate::run(&mut b, false, defer.then_some(defer::Mode::Core), true);
    b.finish(result).map_err(|error| {
        let stopped = matches!(error, ControlledBindError::Interrupted { .. });
        let temporal = (stopped && !b.implied_temporals.is_empty()).then(|| {
            SymmetryLivenessResolution::new(
                opts.symmetry_liveness,
                cfg.symmetry.as_ref().map(|name| name.text.clone()),
                true,
            )
        });
        Box::new(CoreBindFailure { error, temporal })
    })
}
