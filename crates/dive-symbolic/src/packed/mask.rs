//! Short guards on actions that only set or clear bits.
use super::lower::CHECKED_ACTION_LIMIT;
use super::program::{Action, Edge};
use super::word::Packed;

/// A conjunction of literals, optionally excluding a second pattern.
/// For instance, busy and a status different from 3 needs two masked
/// comparisons regardless of the positions occupied by the status.
#[derive(Clone, Copy, Default)]
struct Guard<W> {
    required: W,
    value: W,
    excluded: W,
    except: W,
}

impl<W: Packed> Guard<W> {
    fn accepts(self, row: W) -> bool {
        row & self.required == self.value
            && (self.excluded == W::default() || row & self.excluded != self.except)
    }

    /// A path of decisions, with one constant branch at every step.
    /// A mismatch first rejects the row. Once a mismatch accepts it,
    /// all further mismatches must accept too, and reaching the end
    /// must reject it. Honor complemented edges along the entire path.
    fn read(action: &Action<W>) -> Option<Self> {
        let mut guard = Self::default();
        let mut edge = action.guard;
        let mut flip = false;
        while let Edge::Node { index, negated } = edge {
            let node = action.dag.nodes.get(usize::try_from(index).ok()?)?;
            let bit = W::bit(node.position);
            if bit == W::default() || (guard.required | guard.excluded) & bit != W::default() {
                return None;
            }
            flip ^= negated;
            let (branch, matches_high, accept) = match (node.low, node.high) {
                // On the last test choose the mismatch to continue
                // whichever of the two patterns we are building.
                (Edge::Const(low), Edge::Const(high)) => {
                    if low == high {
                        return None;
                    }
                    let accept = guard.excluded != W::default();
                    (None, low ^ flip == accept, accept)
                }
                (Edge::Const(low), next) => (Some(next), true, low ^ flip),
                (next, Edge::Const(high)) => (Some(next), false, high ^ flip),
                _ => return None,
            };
            if accept {
                guard.excluded |= bit;
                if matches_high {
                    guard.except |= bit;
                }
            } else if guard.excluded == W::default() {
                guard.required |= bit;
                if matches_high {
                    guard.value |= bit;
                }
            } else {
                return None;
            }
            let Some(next) = branch else {
                return Some(guard);
            };
            edge = next;
        }
        None
    }
}

/// The original action or an equivalent masked assignment.
pub(super) struct Step<'a, W> {
    guard: Option<Guard<W>>,
    action: &'a Action<W>,
    pub(super) weight: u64,
}

impl<W: Packed> Step<'_, W> {
    #[allow(
        clippy::inline_always,
        reason = "called for every action on every row; a call costs a third of a search"
    )]
    #[inline(always)]
    pub(super) fn successor(&self, row: W, word: u32) -> Option<W> {
        match self.guard {
            Some(guard) => guard
                .accepts(row)
                .then_some(row & self.action.keep | self.action.set),
            None => self.action.successor(row, word),
        }
    }
}

/// At most one entry per lowered action. A caller can also construct a
/// larger program directly, which keeps the ordinary diagram walk.
pub(super) fn prepare<'a, W: Packed>(
    actions: &'a [Action<W>],
    weights: &[u64],
) -> Vec<Step<'a, W>> {
    let mut steps = Vec::new();
    if actions.len() as u64 > CHECKED_ACTION_LIMIT
        || steps.try_reserve_exact(actions.len()).is_err()
    {
        return steps;
    }
    for (action, weight) in actions
        .iter()
        .zip(weights.iter().copied().chain(std::iter::repeat(1)))
    {
        let guard = if action.copies.is_empty() && action.compute.is_empty() {
            Guard::read(action)
        } else {
            None
        };
        steps.push(Step {
            guard,
            action,
            weight,
        });
    }
    if steps.iter().all(|step| step.guard.is_none()) {
        Vec::new()
    } else {
        steps
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::packed::program::{Dag, Node};

    /// Each group of three bits chooses the side and value of the
    /// constant branch and whether the incoming edge is complemented.
    fn chain(mut code: u32) -> Action {
        let mut dag = Dag::default();
        let mut guard = Edge::Const(true);
        for (index, position) in (0..).zip([61, 15, 2]) {
            let mut low = Edge::Const(code & 1 != 0);
            let mut high = guard;
            if code & 2 != 0 {
                std::mem::swap(&mut low, &mut high);
            }
            dag.nodes.push(Node {
                position,
                low,
                high,
            });
            guard = Edge::Node {
                index,
                negated: code & 4 != 0,
            };
            code >>= 3;
        }
        Action {
            dag,
            guard,
            guard_nodes: 3,
            keep: !(1 << 15),
            set: 1 << 27,
            copies: Vec::new(),
            compute: Vec::new(),
        }
    }

    #[test]
    fn every_three_test_chain_agrees_with_the_diagram() {
        let mut prepared = 0;
        for code in 0..512 {
            let action = chain(code);
            let Some(mask) = Guard::read(&action) else {
                continue;
            };
            prepared += 1;
            for bits in 0..8_u64 {
                let row = (bits & 1) << 61 | (bits & 2) << 14 | (bits & 4);
                assert_eq!(
                    mask.accepts(row),
                    action.dag.holds(action.guard, row),
                    "{code} {bits}"
                );
            }
        }
        // Half end with distinct terminals. Of these three in four
        // have mismatch results false/false, false/true or true/true.
        assert_eq!(prepared, 192);
    }

    #[test]
    fn general_actions_and_weights_stay_in_order() {
        let direct = chain(0);
        let mut copy = direct.clone();
        copy.copies.push((3, 4));
        let mut compute = direct.clone();
        compute.compute.push((6, direct.guard));
        let actions = [direct, copy, compute];
        let plan = prepare(&actions, &[7, 3]);
        assert_eq!(
            plan.iter().map(|step| step.weight).collect::<Vec<_>>(),
            [7, 3, 1]
        );
        assert_eq!(
            plan.iter()
                .map(|step| step.guard.is_some())
                .collect::<Vec<_>>(),
            [true, false, false]
        );
        for (step, action) in plan.iter().zip(&actions) {
            for row in [u64::MAX, 0] {
                assert_eq!(step.successor(row, 64), action.successor(row, 64));
            }
        }
    }
}
