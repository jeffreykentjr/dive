//! One representative per orbit for fresh safety searches with index symmetry.
//!
//! Allocation gives every permuted index the same list of bit positions,
//! distinct from every other index. Binding proves that adjacent swaps
//! preserve Init, admission, each invariant and the multiset of witnesses.
//! Thus sorted lanes identify exactly one state per class, and any member
//! has successors in the same classes and the same total outdegree.

use dive_bdd::Var;

use super::{Walk, step_observed, success, walk};
use crate::bdd::{Bdd, Bit, Manager};
use crate::dialect;
use crate::error::{Error, StopReason};
use crate::input::VIEW_OBLIGATION;
use crate::model::Cx;
use crate::report::{Count, Row};
use crate::schedule::Forward;
use crate::witness::Trace;

pub(super) fn step(cx: &mut Cx<'_>) -> Result<(Row, Option<Trace>), Error> {
    if eligible(cx)? {
        cx.model.complete = None;
        match search(cx) {
            Ok(Some(row)) => return Ok((row, None)),
            // A step between representatives need not be a labeled step.
            // Recover any violation in the original graph. A sort that
            // hits the node limit also gets the ordinary search budget.
            Ok(None) | Err(Error::Stopped(StopReason::NodeBudget { .. })) => {
                cx.manager.collect_garbage();
            }
            Err(error) => return Err(error),
        }
    }
    step_observed(cx, &mut |_, _| Ok(()))
}

fn eligible(cx: &mut Cx<'_>) -> Result<bool, Error> {
    let model = &*cx.model;
    // Value-permutation models have no index roles. Limit comparisons
    // to narrow lanes: their BDD can grow exponentially with lane width.
    let suited = cx.adaptive_layers
        && model.symmetry
        && model.doc.symmetry.is_some()
        && (4..=6).contains(&model.roles.len())
        && model
            .roles
            .first()
            .is_some_and(|lane| (1..=2).contains(&lane.len()))
        && model.doc.temporal.is_empty()
        && model.doc.action_constraints.is_empty()
        && model.doc.step_properties.is_none()
        && model.init_properties.is_empty()
        && model.excluded_effects.is_empty()
        && !model.refining
        && model.no_partials(cx.manager)
        && model
            .properties
            .iter()
            .all(|(name, _)| name != VIEW_OBLIGATION);
    let every = cx.manager.constant(true);
    Ok(suited && !model.leaves_layout(cx.manager, &every)?)
}

fn search(cx: &mut Cx<'_>) -> Result<Option<Row>, Error> {
    let order = Order::new(cx.manager, &cx.model.roles)?;
    let Walk::Closed { depth, reached, .. } = walk(
        cx,
        &mut Forward::default(),
        &mut |_, _| Ok(()),
        None,
        None,
        Some(&|manager, states| order.sort(manager, states)),
    )?
    else {
        return Ok(None);
    };
    // Count one source per class directly. Initial witnesses precede
    // deduplication, and each enabled action still contributes once.
    let admitted = cx.manager.and(&reached, &cx.model.constraint)?;
    let initial = cx.model.initial_generated.clone();
    let counts = dialect::counts(cx, &admitted, false, &initial)?;
    success(
        cx,
        depth,
        &admitted,
        Count(counts.distinct),
        Count(counts.generated),
        false,
    )
    .map(Some)
}

struct Swap {
    descending: Bdd,
    pairs: Vec<(Var, Var)>,
}

struct Order(Vec<Swap>);

impl Order {
    fn new(manager: &mut Manager, roles: &[Vec<Bit>]) -> Result<Self, Error> {
        let mut swaps = Vec::new();
        for (left, right) in roles.iter().zip(roles.iter().skip(1)) {
            let mut descending = manager.constant(false);
            let mut pairs = Vec::new();
            for (&a, &b) in left.iter().zip(right) {
                let x = manager.current(a)?;
                let y = manager.current(b)?;
                let equal = manager.equiv(&x, &y)?;
                // The last unequal slot decides the order.
                descending = manager.ite(&equal, &descending, &x)?;
                pairs.extend([(a.current(), b.current()), (b.current(), a.current())]);
            }
            swaps.push(Swap { descending, pairs });
        }
        Ok(Self(swaps))
    }

    fn sort(&self, manager: &mut Manager, mut states: Bdd) -> Result<Bdd, Error> {
        // Insertion sort. At each comparison only the descending states
        // change. Discarding those states would lose successors when no
        // already sorted member of their class is present in the image.
        for end in 1..=self.0.len() {
            for swap in self.0[..end].iter().rev() {
                let change = manager.and(&states, &swap.descending)?;
                if manager.is_false(&change) {
                    break;
                }
                let ascending = manager.not(&swap.descending)?;
                let keep = manager.and(&states, &ascending)?;
                let moved = manager.rename(&change, &swap.pairs)?;
                states = manager.or(&keep, &moved)?;
            }
        }
        Ok(states)
    }
}

#[cfg(test)]
mod tests {
    use super::{Bit, Error, Manager, Order};
    use crate::Limits;

    #[test]
    fn every_assignment_maps_to_its_sorted_lanes_with_other_fields_fixed() -> Result<(), Error> {
        let mut manager = Manager::new(&Limits::default())?;
        let roles = (0..4).map(|i| vec![Bit(i), Bit(i + 4)]).collect::<Vec<_>>();
        let order = Order::new(&mut manager, &roles)?;
        let bit = |value: u32, i: u32| value & (1_u32 << i) != 0;
        for value in 0..512 {
            let point = (0..9).map(|i| (Bit(i), bit(value, i))).collect::<Vec<_>>();
            let mut lanes = [0, 1, 2, 3].map(|i| (bit(value, i + 4), bit(value, i)));
            lanes.sort_unstable();
            let mut expected = point.clone();
            for (i, (high, low)) in lanes.into_iter().enumerate() {
                expected[i].1 = low;
                expected[i + 4].1 = high;
            }
            let input = manager.cube(&point)?;
            assert_eq!(order.sort(&mut manager, input)?, manager.cube(&expected)?);
        }
        // Sorting a set merges equal orbits, even across ties. There are
        // 35 multisets of four lanes over four codes and two fixed-bit values.
        let all = manager.constant(true);
        let sorted = order.sort(&mut manager, all)?;
        let bits: Vec<_> = (0..9).map(Bit).collect();
        assert_eq!(manager.sat_count(&sorted, &bits)?, 70_u8.into());
        assert_eq!(order.sort(&mut manager, sorted.clone())?, sorted);
        Ok(())
    }
}
