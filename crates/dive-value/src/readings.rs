//! The search over *readings* that both evaluators use to settle a judgment
//! that depends on equalities TLA+ leaves open, such as `TRUE = 1`.
//!
//! A reading decides each open equality (an *atom*) that an evaluation meets,
//! in the order it meets them. The evaluator runs the judgment once per
//! reading; this module chooses the readings and combines their results.
//!
//! - A run starts from a *prefix*, the decisions it must take for its first
//!   atoms; past the prefix every atom starts out distinct (`false`).
//! - The evaluator reports each decision with whether the other value was
//!   also consistent (a *branch*). The next run flips the deepest branch that
//!   is still `false`, which is a depth-first search over every consistent
//!   reading.
//! - A run may stand for many readings at once (it is *partial*): `x \in Nat`
//!   for a string `x` decides `x = 0` and, when that is false, assumes `x` is
//!   no integer at all, leaving `x = 1`, `x = 2`, ... unexplored.
//! - The results combine as [`verdict`] says: one value under every reading
//!   is the answer; two values under two readings both shown realizable are
//!   an unspecified value; anything else is undecided. A partial run can
//!   witness an unspecified value but never an agreement.
//!
//! ```
//! use dive_value::readings::{Leaf, Outcome, Realizable, Verdict, explore};
//!
//! // `TRUE = 1 \/ TRUE # 1`: one atom, and TRUE under both readings.
//! let verdict = explore(|prefix| {
//!     let same = prefix.first().copied().unwrap_or(false);
//!     Leaf {
//!         outcome: Outcome::<bool, ()>::Value(same || !same),
//!         decisions: vec![(same, true)],
//!         realizable: Realizable::Shown,
//!         dead: false,
//!         partial: false,
//!         reading: if same { "TRUE = 1" } else { "TRUE # 1" }.to_owned(),
//!     }
//! });
//! assert_eq!(verdict, Verdict::Agreed(true));
//! ```

/// Marks what this thread is computing as depending on an assumed reading:
/// a set enumerated or hashed meanwhile keeps neither its elements nor its
/// hash, so nothing a reading decides outlives the run.
pub fn note_uncacheable() {
    crate::value::quiet::note_suppressed();
}

/// The most readings one judgment examines, counting every extra call
/// [`charge_call`] records.
pub const LEAF_BOUND: usize = 64;

thread_local! {
    /// The extra calls the runs of the judgment being explored have made.
    static CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Records one extra call a run makes on its own, such as an operator
/// evaluated once for each way of writing an identified value: it counts
/// toward [`LEAF_BOUND`]. Returns whether the judgment is still within it.
#[must_use]
pub fn charge_call() -> bool {
    CALLS.with(|c| {
        c.set(c.get() + 1);
        c.get() < LEAF_BOUND
    })
}

thread_local! {
    static OPEN_OPERANDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Held while an operand that depends on an equality TLA+ leaves open is
/// passed over, and the operands after it are evaluated. Whether TLC reaches
/// those is not known, so none of them may have an effect.
#[derive(Debug)]
pub struct PassedOver(());

impl PassedOver {
    /// Starts to pass over an operand.
    #[must_use]
    pub fn new() -> Self {
        OPEN_OPERANDS.with(|n| n.set(n.get() + 1));
        Self(())
    }

    /// Whether an operand is passed over on this thread.
    #[must_use]
    pub fn active() -> bool {
        OPEN_OPERANDS.with(std::cell::Cell::get) > 0
    }
}

impl Default for PassedOver {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for PassedOver {
    fn drop(&mut self) {
        OPEN_OPERANDS.with(|n| n.set(n.get().saturating_sub(1)));
    }
}

/// The most atoms one reading decides.
pub const ATOM_BOUND: usize = 10;

/// Whether a reading was shown to describe a model of TLA+.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Realizable {
    /// The consistency check accepted every decision.
    Shown,
    /// Some decision's consistency could not be shown either way.
    Unknown,
}

/// The result of one run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome<T, E> {
    /// The judgment's value.
    Value(T),
    /// An evaluation error that does not depend on the reading's atoms.
    Error(E),
    /// The run could not decide: it met a limit or an operation that
    /// observes which representative stands for an identified value.
    Open,
    /// The judgment's value is not one the search can compare; stop.
    Abort,
}

/// One run under one reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf<T, E> {
    /// What the run gave.
    pub outcome: Outcome<T, E>,
    /// Each atom's decision in the order met, with whether the other
    /// decision was consistent too.
    pub decisions: Vec<(bool, bool)>,
    /// Whether the reading was shown realizable.
    pub realizable: Realizable,
    /// Whether the decisions forced by the prefix were inconsistent: the
    /// run describes no model, and its outcome is ignored.
    pub dead: bool,
    /// Whether the run assumed more than its decisions, so that readings
    /// it does not represent were left unexplored.
    pub partial: bool,
    /// The reading in words, for messages.
    pub reading: String,
}

/// The combined result of every reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict<T, E> {
    /// Every reading gave this value.
    Agreed(T),
    /// Every reading gave this error.
    Error(E),
    /// Two realizable readings gave different values: each value with its
    /// reading.
    Unspecified((T, String), (T, String)),
    /// One realizable reading gave a value and another an error: whether the
    /// judgment has a value depends on the reading.
    Mixed,
    /// The readings do not settle the judgment.
    Undecided,
}

/// Runs `run` under every consistent reading, up to [`LEAF_BOUND`], and
/// combines the results with [`verdict`].
pub fn explore<T: Clone + PartialEq, E: Clone + PartialEq>(
    run: impl FnMut(&[bool]) -> Leaf<T, E>,
) -> Verdict<T, E> {
    let outer = CALLS.with(|c| c.replace(0));
    let verdict = explore_runs(run);
    CALLS.with(|c| c.set(outer));
    verdict
}

fn explore_runs<T: Clone + PartialEq, E: Clone + PartialEq>(
    mut run: impl FnMut(&[bool]) -> Leaf<T, E>,
) -> Verdict<T, E> {
    let mut leaves = Vec::new();
    let mut prefix: Vec<bool> = Vec::new();
    loop {
        if leaves.len() + CALLS.with(std::cell::Cell::get) >= LEAF_BOUND {
            return Verdict::Undecided;
        }
        let leaf = run(&prefix);
        if leaf.outcome == Outcome::Abort {
            return Verdict::Undecided;
        }
        let next = next_prefix(&leaf.decisions);
        leaves.push(leaf);
        match next {
            Some(p) => prefix = p,
            None => return verdict(leaves),
        }
    }
}

/// The prefix of the run after one that took `decisions`: the deepest
/// branch still `false` flipped, or `None` when every branch is explored.
#[must_use]
pub fn next_prefix(decisions: &[(bool, bool)]) -> Option<Vec<bool>> {
    let i = decisions
        .iter()
        .rposition(|&(value, branch)| branch && !value)?;
    let mut prefix: Vec<bool> = decisions[..i].iter().map(|&(v, _)| v).collect();
    prefix.push(true);
    Some(prefix)
}

/// Combines the runs of a judgment:
/// - two realizable readings with different values are
///   [`Verdict::Unspecified`];
/// - otherwise, a value under one realizable reading and an error under
///   another are [`Verdict::Mixed`];
/// - otherwise, with no partial run, one value under every live reading is
///   [`Verdict::Agreed`], and one error under every live reading is
///   [`Verdict::Error`];
/// - anything else, a reading that could not decide or no live reading at
///   all, is [`Verdict::Undecided`].
#[must_use]
pub fn verdict<T: Clone + PartialEq, E: Clone + PartialEq>(
    leaves: Vec<Leaf<T, E>>,
) -> Verdict<T, E> {
    let live: Vec<Leaf<T, E>> = leaves.into_iter().filter(|l| !l.dead).collect();
    let shown: Vec<(&T, &str)> = live
        .iter()
        .filter(|l| l.realizable == Realizable::Shown)
        .filter_map(|l| match &l.outcome {
            Outcome::Value(v) => Some((v, l.reading.as_str())),
            _ => None,
        })
        .collect();
    if let Some(&(a, ra)) = shown.first()
        && let Some(&(b, rb)) = shown.iter().find(|(b, _)| *b != a)
    {
        return Verdict::Unspecified((a.clone(), ra.to_owned()), (b.clone(), rb.to_owned()));
    }
    if !shown.is_empty()
        && live
            .iter()
            .any(|l| l.realizable == Realizable::Shown && matches!(l.outcome, Outcome::Error(_)))
    {
        return Verdict::Mixed;
    }
    let Some(first) = live.first() else {
        return Verdict::Undecided;
    };
    if live.iter().any(|l| l.partial) {
        return Verdict::Undecided;
    }
    let all_same = live.iter().all(|l| l.outcome == first.outcome);
    match (&first.outcome, all_same) {
        (Outcome::Value(v), true) => Verdict::Agreed(v.clone()),
        (Outcome::Error(e), true) => Verdict::Error(e.clone()),
        _ => Verdict::Undecided,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaf(
        outcome: Outcome<i32, &'static str>,
        decisions: &[(bool, bool)],
    ) -> Leaf<i32, &'static str> {
        Leaf {
            outcome,
            decisions: decisions.to_vec(),
            realizable: Realizable::Shown,
            dead: false,
            partial: false,
            reading: format!("{decisions:?}"),
        }
    }

    #[test]
    fn the_search_visits_every_branch_once() {
        let mut seen = Vec::new();
        let verdict = explore(|prefix| {
            let a = prefix.first().copied().unwrap_or(false);
            let b = prefix.get(1).copied().unwrap_or(false);
            seen.push((a, b));
            leaf(Outcome::Value(1), &[(a, true), (b, true)])
        });
        assert_eq!(verdict, Verdict::Agreed(1));
        assert_eq!(
            seen,
            vec![(false, false), (false, true), (true, false), (true, true)]
        );
    }

    #[test]
    fn a_forced_decision_is_not_a_branch() {
        let mut runs = 0;
        let _ = explore(|_| {
            runs += 1;
            leaf(Outcome::Value(1), &[(false, false), (true, false)])
        });
        assert_eq!(runs, 1);
    }

    #[test]
    fn two_realizable_values_are_unspecified() {
        let v = verdict(vec![
            leaf(Outcome::Value(1), &[(false, true)]),
            leaf(Outcome::Value(2), &[(true, true)]),
        ]);
        assert!(matches!(v, Verdict::Unspecified((1, _), (2, _))));
    }

    #[test]
    fn an_unknown_reading_cannot_witness() {
        let mut b = leaf(Outcome::Value(2), &[(true, true)]);
        b.realizable = Realizable::Unknown;
        let v = verdict(vec![leaf(Outcome::Value(1), &[(false, true)]), b]);
        assert_eq!(v, Verdict::Undecided);
    }

    #[test]
    fn an_unknown_error_does_not_show_dependence() {
        let mut b = leaf(Outcome::Error("e"), &[(true, true)]);
        b.realizable = Realizable::Unknown;
        let v = verdict(vec![leaf(Outcome::Value(1), &[(false, true)]), b]);
        assert_eq!(v, Verdict::Undecided);
    }

    #[test]
    fn a_dead_reading_is_ignored() {
        let mut b = leaf(Outcome::Value(2), &[(true, true)]);
        b.dead = true;
        let v = verdict(vec![leaf(Outcome::Value(1), &[(false, true)]), b]);
        assert_eq!(v, Verdict::Agreed(1));
    }

    #[test]
    fn errors_never_agree_with_values() {
        let v = verdict(vec![
            leaf(Outcome::Value(1), &[(false, true)]),
            leaf(Outcome::Error("e"), &[(true, true)]),
        ]);
        assert_eq!(v, Verdict::Mixed);
        let v = verdict(vec![
            leaf(Outcome::Error("e"), &[(false, true)]),
            leaf(Outcome::Error("e"), &[(true, true)]),
        ]);
        assert_eq!(v, Verdict::Error("e"));
        let v = verdict(vec![
            leaf(Outcome::Error("e"), &[(false, true)]),
            leaf(Outcome::Error("f"), &[(true, true)]),
        ]);
        assert_eq!(v, Verdict::Undecided);
    }

    #[test]
    fn a_partial_reading_witnesses_but_never_agrees() {
        let mut b = leaf(Outcome::Value(1), &[(false, true)]);
        b.partial = true;
        let v = verdict(vec![leaf(Outcome::Value(1), &[(true, true)]), b.clone()]);
        assert_eq!(v, Verdict::Undecided);
        b.outcome = Outcome::Value(2);
        let v = verdict(vec![leaf(Outcome::Value(1), &[(true, true)]), b]);
        assert!(matches!(v, Verdict::Unspecified((1, _), (2, _))));
    }

    #[test]
    fn an_open_reading_leaves_agreement_undecided() {
        let v = verdict(vec![
            leaf(Outcome::Value(1), &[(false, true)]),
            leaf(Outcome::Open, &[(true, true)]),
        ]);
        assert_eq!(v, Verdict::Undecided);
    }

    #[test]
    fn the_search_stops_at_its_bound() {
        let mut runs = 0;
        let v = explore(|prefix| {
            runs += 1;
            let mut d: Vec<(bool, bool)> = prefix.iter().map(|&b| (b, true)).collect();
            while d.len() < 8 {
                d.push((false, true));
            }
            leaf(Outcome::Value(1), &d)
        });
        assert_eq!(v, Verdict::Undecided);
        assert_eq!(runs, LEAF_BOUND);
    }
}
