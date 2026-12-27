//! Forward images for exhaustive search. Clustered relations are temporary
//! inputs to expansion; counts, deadlock, witnesses and proofs use raw actions.

use dive_bdd::{BddError, BddManager, ImageAction};

use crate::bdd::{Bdd, Manager};
use crate::error::{Error, StopReason};
use crate::model::{Cx, Parts};
use crate::search;

/// The limit used by the recorded replay comparison (ADR 0167).
const CLUSTER_NODES: usize = 10_000;
/// The default threshold for dropping history in a one-shot search.
const HISTORY_NODES: usize = 1 << 20;
/// Bound retention even on machines with a very large automatic allowance.
const MAX_HISTORY_NODES: usize = 1 << 23;

/// The native expansion actions for one bound model and check.
#[derive(Default)]
pub(crate) struct Forward {
    actions: Option<Vec<ImageAction<Bdd>>>,
    raw_only: bool,
}

impl Forward {
    /// Apply the same raw relation on every layer. Cache just the native
    /// expansion form, and drop it before retrying an image at the node limit.
    pub(crate) fn image(&mut self, cx: &mut Cx<'_>, sources: &Bdd) -> Result<Bdd, Error> {
        if self.raw_only {
            return forward(cx, sources);
        }
        if self.actions.is_none() {
            let raw = expansion(cx)?
                .into_iter()
                .map(native_action)
                .collect::<Vec<_>>();
            self.actions = if cx.model.single_partition {
                Some(raw)
            } else {
                match cx.manager.native_mut().cluster(&raw, CLUSTER_NODES) {
                    Ok(clustered) => Some(clustered),
                    Err(BddError::NodeBudgetExceeded { .. }) => Some(raw),
                    Err(error) => return Err(error.into()),
                }
            };
        }
        let actions = self.actions.as_deref().unwrap_or_default();
        match cx.manager.image(sources, actions, cx.image_threads.max(1)) {
            Err(Error::Stopped(StopReason::NodeBudget { .. })) => {
                self.actions = None;
                self.raw_only = true;
                cx.manager.collect_garbage();
                forward(cx, sources)
            }
            result => result,
        }
    }
}

/// Adjacent witnesses with the same guard and shared partitions give
/// the very same image for every source set. Keep one copy for union
/// only. In particular, counting still uses all the original witnesses.
pub(crate) fn expansion(cx: &mut Cx<'_>) -> Result<Vec<(Bdd, Parts)>, Error> {
    let mut actions = search::actions(cx)?;
    if cx.model.effects.len() < actions.len() {
        actions.dedup_by(|a, b| a.0 == b.0 && std::rc::Rc::ptr_eq(&a.1, &b.1));
    }
    Ok(actions)
}

/// A small set of actions is cheaper to expand directly. The first
/// multi-part panel row that benefited had 112 actions.
const GROUP_AT: usize = 64;

/// Group the relations only for an exact-depth path image. The raw
/// actions still define witnesses, including stuttering and revisits.
pub(crate) fn path_image(cx: &mut Cx<'_>, sources: &Bdd) -> Result<Bdd, Error> {
    let actions = expansion(cx)?;
    if actions.len() >= GROUP_AT && actions.iter().any(|(_, parts)| parts.len() > 1) {
        match grouped_image(cx.manager, sources, &actions) {
            Err(Error::Stopped(StopReason::NodeBudget { .. })) => cx.manager.collect_garbage(),
            result => return result,
        }
    }
    raw_image(cx, sources, actions)
}

fn grouped_image(
    manager: &mut Manager,
    sources: &Bdd,
    actions: &[(Bdd, Parts)],
) -> Result<Bdd, Error> {
    let raw = actions
        .iter()
        .cloned()
        .map(native_action)
        .collect::<Vec<_>>();
    let clustered = manager.native_mut().cluster(&raw, CLUSTER_NODES)?;
    drop(raw);
    let grouped = group(manager, &clustered, CLUSTER_NODES)?;
    drop(clustered);
    manager.image(sources, &grouped, 1)
}

/// Once a guard is part of a single relation, conjoining the source,
/// quantifying and renaming all distribute over union. Combine only
/// identical projections, splitting the group at the cluster limit.
fn group(
    manager: &mut Manager,
    actions: &[ImageAction<Bdd>],
    limit: usize,
) -> Result<Vec<ImageAction<Bdd>>, Error> {
    let mut last = std::collections::BTreeMap::new();
    let mut output = Vec::new();
    for action in actions {
        manager.check()?;
        if let [part] = action.parts.as_slice()
            && manager.is_true(&action.guard)
            && manager.dag_size(&part.relation)? <= limit
        {
            let key = (&part.quantify, &part.rename);
            if let Some(&index) = last.get(&key) {
                let prior: &mut ImageAction<Bdd> = &mut output[index];
                let relation = &mut prior.parts[0].relation;
                let joined = manager.or(relation, &part.relation)?;
                if manager.dag_size(&joined)? <= limit {
                    *relation = joined;
                    continue;
                }
            }
            last.insert(key, output.len());
        }
        output.push(action.clone());
    }
    Ok(output)
}

fn native_action((guard, parts): (Bdd, Parts)) -> ImageAction<Bdd> {
    ImageAction {
        guard,
        parts: parts.to_vec(),
    }
}

/// The raw union of every action's image, in action order.
/// # Errors
/// A stop, or the error of building the actions' partitions.
pub fn forward(cx: &mut Cx<'_>, sources: &Bdd) -> Result<Bdd, Error> {
    let actions = expansion(cx)?;
    raw_image(cx, sources, actions)
}

fn raw_image(cx: &mut Cx<'_>, sources: &Bdd, actions: Vec<(Bdd, Parts)>) -> Result<Bdd, Error> {
    let mut successors = cx.manager.constant(false);
    for (guard, parts) in actions {
        let emitted = search::image(cx, sources, &guard, &parts)?;
        successors = cx.manager.or(&successors, &emitted)?;
    }
    Ok(successors)
}

/// A one-shot check keeps its layers until they compete with the diagrams
/// it needs for the search. A retained revision keeps them all.
pub(crate) fn history_budget(cx: &Cx<'_>) -> Option<usize> {
    if !cx.adaptive_layers {
        return None;
    }
    // Count all nodes held by the manager, including pending garbage.
    // Preserve the half-budget cutoff for small checks. With room to
    // spare, use up to 1/32 of the node budget before discarding layers
    // and paying for another search if a later violation needs them.
    Some(cx.limits.node_budget.map_or(HISTORY_NODES, |nodes| {
        let threshold = (nodes / 32).clamp(HISTORY_NODES, MAX_HISTORY_NODES);
        threshold.min((nodes / 2).max(1))
    }))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use num_bigint::BigUint;

    use super::{Forward, expansion, forward, history_budget};
    use crate::Limits;
    use crate::bdd::Manager;
    use crate::bind;
    use crate::count;
    use crate::error::{Error, StopReason};
    use crate::input::{InputFormat, NamedExpr, SymbolicInput};
    use crate::model::Cx;

    type Checked<T> = Result<T, Box<dyn std::error::Error>>;

    /// Five actions over a counter and a set of marks: 512 reachable states,
    /// the marks keeping the parity of the counter.
    const SOURCE: &str = r"---- MODULE Scheduled ----
EXTENDS Integers
VARIABLES x, marks
TypeInvariant == /\ x \in 0..31 /\ marks \subseteq 0..4
Init == /\ x = 0 /\ marks = {}
Next == \E i \in 0..4 :
          /\ x' = (x + 1) % 32
          /\ marks' = IF i \in marks THEN marks \ {i} ELSE marks \cup {i}
====
";

    fn input(source: &str) -> Checked<SymbolicInput> {
        let analysis =
            dive_sema::analyze_source("Scheduled.tla", source, &dive_sema::Options::default());
        let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
        let body = |name: &str| {
            ir.root_def(name)
                .map(|id| ir.def(id).body)
                .ok_or_else(|| format!("no {name}"))
        };
        Ok(SymbolicInput {
            format: InputFormat::Safety,
            ir: Arc::clone(&ir),
            init: body("Init")?,
            next: body("Next")?,
            invariants: vec![NamedExpr {
                name: "TypeInvariant".to_owned(),
                expr: body("TypeInvariant")?,
            }],
            assumptions: Vec::new(),
            check_deadlock: false,
            constants: Vec::new(),
            action_constraints: Vec::new(),
            constraints: Vec::new(),
            explicit_deadlock: false,
            overrides: BTreeMap::new(),
            profile: crate::input::Profile::Tlc,
            specification: None,
            init_properties: Vec::new(),
            step_properties: None,
            temporal: Vec::new(),
            symmetry: None,
        })
    }

    /// The reachable states of `input` under `budget` through [`Forward`],
    /// whether it fell back to raw actions, and the manager's peak nodes.
    fn closure(
        input: &SymbolicInput,
        budget: Option<usize>,
        threads: usize,
    ) -> Result<(BigUint, bool, usize), Error> {
        let limits = budget.map_or_else(Limits::default, |nodes| {
            Limits::default().with_node_budget(nodes)
        });
        let mut manager = Manager::new(&limits)?;
        let request = bind::Request {
            input,
            type_invariant: Some("TypeInvariant"),
            order_by_path: false,
            single_partition: false,
            learned: None,
            direct_induction: false,
            defer_escapes: false,
        };
        let mut bound = bind::step(&mut manager, &request, &limits)?;
        let ir = Arc::clone(&input.ir);
        let mut cx = Cx::new(
            &ir,
            &mut manager,
            &mut bound.model,
            &*bound.dialect,
            &limits,
        );
        cx.image_threads = threads;
        let mut forward = Forward::default();
        let mut reached = cx.model.initial.clone();
        let mut frontier = reached.clone();
        while !cx.manager.is_false(&frontier) {
            let image = forward.image(&mut cx, &frontier)?;
            let unseen = cx.manager.not(&reached)?;
            frontier = cx.manager.and(&image, &unseen)?;
            reached = cx.manager.or(&reached, &frontier)?;
        }
        let states = count::state_count(&mut cx, &reached)?;
        Ok((states, forward.raw_only, cx.manager.stats().peak_nodes))
    }

    /// The raw retry after a clustered image runs out of nodes runs in the
    /// same manager, so the caller's node budget still bounds it: every
    /// budget either gives the unbounded closure with a peak within the
    /// budget, or reports the node-budget stop.
    #[test]
    fn the_raw_retry_stays_within_the_node_budget() -> Checked<()> {
        let input = input(SOURCE)?;
        let (expected, _, _) = closure(&input, None, 1)?;
        assert_eq!(expected, BigUint::from(512_u32));
        let mut retried = 0;
        let mut stopped = 0;
        for threads in [1, 4] {
            for budget in (25..=4_000).step_by(25) {
                match closure(&input, Some(budget), threads) {
                    Ok((states, raw_only, peak)) => {
                        assert_eq!(states, expected, "budget {budget}, {threads} threads");
                        if threads == 1 {
                            assert!(peak <= budget, "peak {peak} over budget {budget}");
                        }
                        retried += usize::from(raw_only);
                    }
                    Err(Error::Stopped(StopReason::NodeBudget { budget: reported })) => {
                        assert_eq!(reported, budget);
                        stopped += 1;
                    }
                    Err(other) => return Err(format!("budget {budget}: {other:?}").into()),
                }
            }
        }
        assert!(stopped > 0, "no budget was small enough to stop");
        assert!(retried > 0, "no budget exercised the raw retry");
        Ok(())
    }

    /// The four copies of the first witness share an image. The fifth
    /// has the same update but a different guard (needed at Init), and
    /// the sixth has the same guard but a different update.
    #[test]
    fn images_share_repeated_witnesses_without_losing_multiplicity() -> Checked<()> {
        let input = input(
            r"---- MODULE Scheduled ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..2
Init == x = 2
Next == \/ \E i \in 1..4 : x < 2 /\ x' = 1
        \/ x > 0 /\ x' = 1
        \/ x < 2 /\ x' = 2
====
",
        )?;
        let limits = Limits::default();
        for single_partition in [false, true] {
            let mut manager = Manager::new(&limits)?;
            let request = bind::Request {
                input: &input,
                type_invariant: Some("TypeInvariant"),
                order_by_path: false,
                single_partition,
                learned: None,
                direct_induction: false,
                defer_escapes: false,
            };
            let mut bound = bind::step(&mut manager, &request, &limits)?;
            let mut cx = Cx::new(
                &input.ir,
                &mut manager,
                &mut bound.model,
                &*bound.dialect,
                &limits,
            );
            assert_eq!(expansion(&mut cx)?.len(), 3);
            let mut scheduled = Forward::default();
            let initial = cx.model.initial.clone();
            let first = forward(&mut cx, &initial)?;
            assert_eq!(scheduled.image(&mut cx, &initial)?, first);
            let next = forward(&mut cx, &first)?;
            assert_eq!(scheduled.image(&mut cx, &first)?, next);
            let counts = count::counts(&mut cx, &next, false, &1_u8.into())?;
            assert_eq!(counts.distinct, 2_u8.into());
            assert_eq!(counts.generated, 8_u8.into());
            assert_eq!(crate::search::actions(&mut cx)?.len(), 6);
        }
        Ok(())
    }

    #[test]
    fn only_fully_guarded_matching_projections_share_a_path_image() -> Checked<()> {
        use crate::bdd::Bit;
        use dive_bdd::{ImageAction, ImagePart};
        let mut manager = Manager::with_bits(["x", "y"], &Limits::default())?;
        let yes = manager.constant(true);
        let (x, y) = (Bit(0), Bit(1));
        let first = manager.current(x)?;
        let second = manager.current(y)?;
        let xn = manager.next(x)?;
        let yn = manager.next(y)?;
        let off = manager.not(&first)?;
        let from_first = manager.and(&off, &xn)?;
        let clear = manager.not(&xn)?;
        let from_second = manager.and(&second, &clear)?;
        let part = |bit: Bit, relation| ImagePart {
            relation,
            quantify: vec![bit.current()],
            rename: vec![(bit.next(), bit.current())],
        };
        let x1 = part(x, from_first);
        let x2 = part(x, from_second);
        let y1 = part(y, yn);
        let action = |guard, parts| ImageAction { guard, parts };
        let actions = [
            action(yes.clone(), vec![x1.clone()]),
            action(yes.clone(), vec![y1.clone()]),
            action(second.clone(), vec![x1.clone()]),
            action(yes.clone(), vec![x1, y1]),
            action(yes.clone(), vec![]),
            action(yes, vec![x2]),
        ];
        let grouped = super::group(&mut manager, &actions, 8)?;
        assert_eq!(grouped.len(), 5);
        assert_eq!(super::group(&mut manager, &actions, 3)?.len(), 6);
        for mask in 0..16 {
            let mut sources = manager.constant(false);
            for i in 0..4 {
                if (mask >> i) & 1 == 1 {
                    let point = manager.encoding(&[first.clone(), second.clone()], i)?;
                    sources = manager.or(&sources, &point)?;
                }
            }
            let expected = manager.image(&sources, &actions, 1)?;
            assert_eq!(manager.image(&sources, &grouped, 1)?, expected);
        }
        Ok(())
    }

    /// The cutoff grows with a large budget, is bounded at both ends,
    /// and does not apply to retained revisions.
    #[test]
    fn history_budget_follows_the_node_budget() -> Checked<()> {
        let input = input(SOURCE)?;
        let unbounded = Limits::default();
        let mut manager = Manager::new(&unbounded)?;
        let request = bind::Request {
            input: &input,
            type_invariant: Some("TypeInvariant"),
            order_by_path: false,
            single_partition: false,
            learned: None,
            direct_induction: false,
            defer_escapes: false,
        };
        let mut bound = bind::step(&mut manager, &request, &unbounded)?;
        let ir = Arc::clone(&input.ir);
        let mut budget_of = |node_budget: Option<usize>, adaptive: bool| {
            let limits = node_budget.map_or_else(Limits::default, |nodes| {
                Limits::default().with_node_budget(nodes)
            });
            let mut cx = Cx::new(
                &ir,
                &mut manager,
                &mut bound.model,
                &*bound.dialect,
                &limits,
            );
            cx.adaptive_layers = adaptive;
            history_budget(&cx)
        };
        assert_eq!(budget_of(None, true), Some(1 << 20));
        assert_eq!(budget_of(Some(1_000), true), Some(500));
        assert_eq!(budget_of(Some(1_001), true), Some(500));
        assert_eq!(budget_of(Some(1), true), Some(1));
        assert_eq!(budget_of(Some((2 << 20) + 6), true), Some(1 << 20));
        assert_eq!(budget_of(Some((32 << 20) + 31), true), Some(1 << 20));
        assert_eq!(budget_of(Some((32 << 20) + 32), true), Some((1 << 20) + 1));
        assert_eq!(budget_of(Some(178_956_970), true), Some(5_592_405));
        assert_eq!(budget_of(Some(256 << 20), true), Some(1 << 23));
        assert_eq!(budget_of(Some(usize::MAX), true), Some(1 << 23));
        assert_eq!(budget_of(Some(usize::MAX), false), None);
        assert_eq!(budget_of(Some(1_000), false), None);
        assert_eq!(budget_of(None, false), None);
        Ok(())
    }
}
