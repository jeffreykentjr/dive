//! One seeded walk. Each frontier is a singleton, including on a revisit.
//! Only a sampled edge can falsify an action property.
//!
//! As in TLC, a sampled state is checked even when a `CONSTRAINT` or an
//! `ACTION_CONSTRAINT` excludes it. The walk never continues from such a
//! state: it draws again from the admitted ones.

use super::{
    Bdd, Cx, Ending, Error, Json, Row, Stage, Trace, TrialError, deadlocked, image, rejected,
    search, step_box, violated, with_rejected,
};
use crate::witness;

struct Stream(u64);

impl Stream {
    // SplitMix64, as in dive-explore's reservoir sampler.
    fn bit(&mut self) -> bool {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) & 1 != 0
    }

    // For each bit prefer a random branch if satisfiable. An impossible
    // choice forces the opposite branch. Free bits also consume a draw.
    fn choose(&mut self, cx: &mut Cx<'_>, mut states: Bdd) -> Result<Bdd, Error> {
        let mut literals = Vec::new();
        for bit in cx.model.variables() {
            cx.limits.check()?;
            let prefer = self.bit();
            let remaining = cx.manager.restrict(&states, &[(bit, prefer)])?;
            let value = if cx.manager.is_false(&remaining) {
                states = cx.manager.restrict(&states, &[(bit, !prefer)])?;
                !prefer
            } else {
                states = remaining;
                prefer
            };
            literals.push((bit, value));
        }
        if !cx.manager.is_true(&states) {
            return Err(Error::Bug(
                "incomplete symbolic simulation choice".to_owned(),
            ));
        }
        cx.manager.cube(&literals)
    }
}

/// What the last of `layers`, a single state, breaks: an invariant, or a
/// property on the way into it. `admitted` is that state, or false when a
/// constraint excludes it.
fn broken(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    admitted: &Bdd,
    properties: &[(String, Bdd)],
) -> Result<Option<(Row, Option<Trace>)>, Error> {
    let Some((state, before)) = layers.split_last() else {
        return Ok(None);
    };
    cx.model.check_state_partials(cx.manager, state, admitted)?;
    if let Some(failure) = violated(cx, layers, state, properties)? {
        return Ok(Some(failure));
    }
    let failure = match before.last() {
        None => search::broken_initially(cx, state)?,
        Some(source) => step_box::violation_at(cx, source, Some(state))?,
    };
    match failure {
        Some((ending, target)) => search::failure(cx, layers, &target, &ending, false).map(Some),
        None => Ok(None),
    }
}

pub(super) fn walk(
    cx: &mut Cx<'_>,
    seed: i64,
    bound: u32,
    clock: &mut dyn FnMut() -> f64,
    example: &mut Option<Json>,
) -> Result<(Row, Option<Trace>, Vec<f64>), TrialError> {
    let mut stream = Stream(seed.cast_unsigned());
    let mut layers = Vec::new();
    let mut timings = Vec::new();
    let properties = cx.model.properties.clone();
    let deadlock = deadlocked(cx)?;
    let mut row = Row::new();
    let mut trace = None;
    'walk: for _ in 0..=bound {
        cx.limits.check()?;
        let start = clock();
        let (choices, beyond) = match layers.last() {
            None => (cx.model.initial.clone(), None),
            Some(source) => (image(cx, source, Stage::Layer)?, rejected(cx, source)?),
        };
        let admitted = cx.manager.and(&choices, &cx.model.constraint)?;
        let sampled = with_rejected(cx, &choices, beyond.as_ref())?;
        let mut taken = None;
        for pool in [sampled.clone(), admitted.clone()] {
            if cx.manager.is_false(&pool) {
                break;
            }
            let state = stream.choose(cx, pool)?;
            let inside = cx.manager.and(&state, &admitted)?;
            layers.push(state);
            if let Some(failure) = broken(cx, &layers, &inside, &properties)? {
                (row, trace) = failure;
                break 'walk;
            }
            if !cx.manager.is_false(&inside) {
                taken = Some(inside);
                break;
            }
            layers.pop();
        }
        // TLC reads the constraints of every state the walk could enter, so
        // one that cannot be evaluated is an error even where the walk drew
        // another state or an `ACTION_CONSTRAINT` rejects the step: TLC reads
        // the `CONSTRAINT` first. An `ACTION_CONSTRAINT` that cannot be
        // evaluated is recorded at its source, which `check_action_partials`
        // checks.
        cx.model.check_constraint_partials(cx.manager, &sampled)?;
        let Some(state) = taken else {
            if layers.is_empty() {
                return Err(
                    Error::refusal("symbolic simulation has no admitted initial state").into(),
                );
            }
            break;
        };
        cx.model.check_action_partials(cx.manager, &state)?;
        if let Some(disabled) = &deadlock {
            let stuck = cx.manager.and(&state, disabled)?;
            if !cx.manager.is_false(&stuck) {
                (row, trace) = search::failure(cx, &layers, &state, &Ending::Deadlock, false)?;
                break;
            }
        }
        timings.push(((clock() - start) * 1e9).round() / 1e9);
    }
    if trace.is_none() {
        *example =
            Some(witness::example(cx, &layers)?.ok_or_else(|| {
                Error::Bug("a symbolic simulation without a behavior".to_owned())
            })?);
        row.insert("verdict", "simulated");
    }
    row.insert("seed", seed)
        .insert("path_depth", layers.len() - 1)
        .insert("model_proved", false);
    Ok((row, trace, timings))
}
