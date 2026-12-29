//! Replay evaluates a constant definition at its first use, once, and not at
//! all when the word needs no value of it.
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use dive_eval::{HostControl, Interrupted, Options};
use dive_model::Recipe;
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Counts the evaluator's polls, one for every 1,024 loop steps.
#[derive(Debug, Default)]
struct Polls(AtomicU64);

impl HostControl for Polls {
    fn check(&self) -> Result<(), Interrupted> {
        self.0.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }
}

/// The polls of one evaluation of `Slow`.
const ONCE: u64 = 1 << 10;

/// Replays `x = 0, 1, 2, 3` as a violation of `Inv`.
fn replay(
    invariant: &str,
    options: Options,
) -> Result<(Validation, u64), Box<dyn std::error::Error>> {
    replay_with(invariant, "x > 9 => Slow", "", options)
}

/// [`replay`] of a model with the constraint `Limit == {limit}` in `more`.
fn replay_with(
    invariant: &str,
    limit: &str,
    more: &str,
    options: Options,
) -> Result<(Validation, u64), Box<dyn std::error::Error>> {
    let source = format!(
        r"---- MODULE Late ----
EXTENDS Naturals
VARIABLE x
Slow == \A i \in 1..1048576 : i > 0
Bad == 1 \div 0 = 1
Init == x = 0
Next == x' = x + 1
Inv == {invariant}
Limit == {limit}
====
"
    );
    let analysis = dive_sema::analyze_source("Late.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let config = dive_config::parse(&format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{more}"))
        .into_config()
        .ok_or("config")?;
    let recipe = Recipe::new(Arc::new(dive_ir::lower(&analysis)?), config, options, true);
    let mut doc = TraceDoc::behavior((0..4).map(|x| json!({"x": x})).collect())?;
    doc.ending = Some(Ending::Invariant("Inv".into()));
    let polls = Arc::new(Polls::default());
    let (report, _) = Session::new(recipe, None).read_controlled(&doc, polls.clone())?;
    Ok((report.validation, polls.0.load(Ordering::Relaxed)))
}

#[test]
fn a_constant_the_word_does_not_need_is_not_evaluated() -> TestResult {
    for invariant in ["x < 3", r"x < 3 /\ (x > 9 => Slow)"] {
        let (validation, polls) = replay(invariant, Options::dive())?;
        assert_eq!(validation, Validation::Valid, "{invariant}");
        assert!(polls < ONCE / 2, "{invariant}: {polls}");
    }
    Ok(())
}

/// A constant that a constraint reads as a formula waits for its use as well.
#[test]
fn a_constant_in_a_constraint_waits_for_its_use() -> TestResult {
    for more in ["CONSTRAINT Limit\n", "ACTION_CONSTRAINT Limit\n"] {
        for (limit, evaluated) in [
            ("x > 9 => Slow", false),
            (r"Slow /\ x < 9", true),
            ("x < 9", false),
        ] {
            let (validation, polls) = replay_with("x < 3", limit, more, Options::dive())?;
            assert_eq!(validation, Validation::Valid, "{more}: {limit}");
            let range = if evaluated {
                ONCE..2 * ONCE
            } else {
                0..ONCE / 2
            };
            assert!(range.contains(&polls), "{more}: {limit}: {polls}");
        }
    }
    Ok(())
}

#[test]
fn a_constant_every_state_needs_is_evaluated_once() -> TestResult {
    let (validation, polls) = replay(r"Slow /\ x < 3", Options::dive())?;
    assert_eq!(validation, Validation::Valid);
    assert!((ONCE..2 * ONCE).contains(&polls), "{polls}");
    Ok(())
}

/// An error in a constant is the error of the use that meets it.
#[test]
fn a_failing_constant_counts_only_where_it_is_used() -> TestResult {
    for options in [Options::dive(), Options::tlc()] {
        for invariant in ["x < 3", r"x < 3 /\ (x > 9 => Bad)", r"x < 3 /\ Bad"] {
            let (validation, _) = replay(invariant, options)?;
            let used = invariant.ends_with("/\\ Bad");
            assert_eq!(
                validation == Validation::Valid,
                !used,
                "{invariant}: {validation:?}"
            );
        }
    }
    Ok(())
}
