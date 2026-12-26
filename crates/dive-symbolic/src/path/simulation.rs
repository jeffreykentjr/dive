//! One seeded walk. Each frontier is a singleton, including on a revisit.
//! Only a sampled edge can falsify an action property.

use super::{
    Bdd, Cx, Ending, Error, Json, Row, Stage, Trace, TrialError, deadlocked, image, search,
    step_box, violated,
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
    for _ in 0..=bound {
        cx.limits.check()?;
        let start = clock();
        let choices = match layers.last() {
            None => cx.model.initial.clone(),
            Some(source) => image(cx, source, Stage::Layer)?,
        };
        let choices = cx.manager.and(&choices, &cx.model.constraint)?;
        if cx.manager.is_false(&choices) {
            if layers.is_empty() {
                return Err(
                    Error::refusal("symbolic simulation has no admitted initial state").into(),
                );
            }
            break;
        }
        let state = stream.choose(cx, choices)?;
        layers.push(state.clone());
        cx.model.check_invariant_partials(cx.manager, &state)?;
        if let Some(failure) = violated(cx, &layers, &state, &properties)? {
            (row, trace) = failure;
            break;
        }
        let failure = if layers.len() == 1 {
            search::broken_initially(cx, &state)?
        } else {
            step_box::violation_at(cx, &layers[layers.len() - 2], Some(&state))?
        };
        if let Some((ending, target)) = failure {
            (row, trace) = search::failure(cx, &layers, &target, &ending, false)?;
            break;
        }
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
