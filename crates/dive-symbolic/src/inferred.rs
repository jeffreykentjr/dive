//! Search over a layout inferred from `Init`, for a model whose configured
//! invariants give no usable finite layout.
//!
//! The layout is the one `symbolic-path` infers
//! ([`InferredPathDialect`]). Each trial binds the relation over its layout
//! and searches it. An assignment that leaves the layout is recorded on its
//! exact source guard, so the search refuses only when an admitted reachable
//! state takes one; the next trial then binds over the layout grown by the
//! recorded alternatives. A search that ends without that refusal is exact.
//! The packed strategy runs the same loop ([`over_layouts`]).

use std::sync::Arc;

use crate::bdd::Manager;
use crate::error::{Error, LayoutExit, require};
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::model::{Bound, Cx};
use crate::path::{self, InferredPathDialect};
use crate::property::infer;
use crate::report::Row;
use crate::search;
use crate::temporal;
use crate::witness::Trace;

/// The most layouts one check searches. Every trial adds an alternative to
/// some field, so a counter needs one trial per value; a field holds at most
/// [`infer::FIELD_LIMIT`].
pub const TRIALS: usize = infer::FIELD_LIMIT;

/// Searches `input` over an inferred layout.
///
/// # Errors
///
/// A refusal of the bind, of the search or of the layout's growth, or a
/// stop.
pub fn search(
    input: &SymbolicInput,
    image_threads: usize,
    limits: &Limits,
) -> Result<(Row, Option<Trace>), Error> {
    over_layouts(input, limits, |cx| {
        cx.image_threads = image_threads;
        let (mut row, mut trace) = search::step(cx)?;
        if trace.is_none() && !input.temporal.is_empty() {
            trace = temporal::step(cx, &input.temporal, &mut row)?;
        }
        Ok((row, trace))
    })
}

/// Runs `attempt` on the relation of `input` bound over an inferred layout,
/// again over a grown layout each time it returns
/// [`Error::LeavesLayout`].
///
/// `attempt` must return that error whenever a state it expands takes an
/// assignment outside the layout: any other result is taken as exact.
///
/// ```no_run
/// # fn run(input: &dive_symbolic::SymbolicInput) -> Result<(), dive_symbolic::Error> {
/// let limits = dive_symbolic::Limits::default();
/// let width = dive_symbolic::over_layouts(input, &limits, |cx| Ok(cx.model.width))?;
/// # let _ = width;
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// A refusal of the bind, of `attempt` or of the layout's growth, or a
/// stop. `SYMMETRY` is refused.
pub fn over_layouts<T>(
    input: &SymbolicInput,
    limits: &Limits,
    mut attempt: impl FnMut(&mut Cx<'_>) -> Result<T, Error>,
) -> Result<T, Error> {
    require(input.symmetry.is_none(), "symmetry over an inferred layout")?;
    let mut layout = None;
    let mut escaped = infer::Escapes::new();
    for _ in 0..TRIALS {
        limits.check()?;
        let mut manager = Manager::new(limits)?;
        let dialect = Box::new(InferredPathDialect::over(layout.take()));
        let mut bound = path::bind_path(&mut manager, input, None, dialect, limits)?;
        let outcome = {
            let ir = Arc::clone(&bound.model.doc.ir);
            let mut cx = Cx::new(&ir, &mut manager, &mut bound.model, &*bound.dialect, limits);
            attempt(&mut cx)
        };
        match outcome {
            Err(Error::LeavesLayout(_)) => {}
            done => return done,
        }
        escaped = bound
            .dialect
            .as_any()
            .downcast_ref::<InferredPathDialect>()
            .ok_or_else(|| Error::Bug("an inferred bind without its dialect".to_owned()))?
            .escapes();
        if escaped.is_empty() {
            return Err(Error::LeavesLayout(LayoutExit::Reached));
        }
        let Bound { model, dialect } = &mut bound;
        let ir = Arc::clone(&model.doc.ir);
        let mut cx = Cx::new(&ir, &mut manager, model, &**dialect, limits);
        layout = Some(infer::grow_layout(&mut cx, &escaped)?);
    }
    Err(infer::gave_up(&escaped))
}
