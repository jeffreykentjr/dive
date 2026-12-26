//! Select the search used for a fresh check without an observer.

use super::{Cx, Error, Row, Trace, step_observed};

pub(super) fn step(cx: &mut Cx<'_>) -> Result<(Row, Option<Trace>), Error> {
    step_observed(cx, &mut |_, _| Ok(()))
}
