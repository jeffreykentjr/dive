//! A budget that expires at any point of a safety search, including while
//! the deciding state is recorded and its word rebuilt, stops the search or
//! leaves its exact result: never a verdict without its counterexample
//! (#1609).
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use dive_runtime::CheckOptions;

/// A violation at depth 4 of a model with 64 state variables, the core's
/// most: as many as the heap's work polls between two consultations of its
/// control, so that recording the deciding state consults it once.
fn spec() -> String {
    let vars: Vec<String> = (1..64).map(|i| format!("v{i}")).collect();
    let init = vars
        .iter()
        .fold(String::new(), |init, v| init + " /\\ " + v + " = 0");
    format!(
        "---- MODULE B ----\nEXTENDS Naturals\nVARIABLES x, {}\nInit == x = 0{init}\nNext == x' = x + 1 /\\ UNCHANGED <<{}>>\nInv == x < 3\n====\n",
        vars.join(", "),
        vars.join(", ")
    )
}

/// Lets evaluation proceed for `left` more consultations, then stops it
/// for good, as an expired budget does.
#[derive(Debug)]
struct Expires {
    left: AtomicUsize,
    consulted: AtomicUsize,
    expired: Arc<AtomicBool>,
}

impl dive_core::eval::WorkControl for Expires {
    fn proceed(&self) -> bool {
        self.consulted.fetch_add(1, Ordering::Relaxed);
        if self
            .left
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_sub(1))
            .is_err()
        {
            self.expired.store(true, Ordering::Relaxed);
        }
        !self.expired.load(Ordering::Relaxed)
    }
}

fn explore(workers: usize, left: usize) -> (dive_explore::Outcome, usize) {
    let source = spec();
    let analysis = dive_sema::analyze_source("B.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let cfg = dive_config::parse("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .into_config()
        .expect("config");
    let options = CheckOptions {
        workers,
        ..CheckOptions::dive(0)
    };
    let opts = dive_core::Opts::default();
    let prepared = super::prepare(&ir, &cfg, &options, false, opts, false)
        .unwrap_or_else(|r| panic!("core refused: {:?}", r.verdict));
    let expired = Arc::new(AtomicBool::new(false));
    let control = Arc::new(Expires {
        left: AtomicUsize::new(left),
        consulted: AtomicUsize::new(0),
        expired: Arc::clone(&expired),
    });
    let work: Arc<dyn dive_core::eval::WorkControl> = control.clone();
    // The run's own polls see the same expiry, as both read one budget.
    let poll = || {
        let _ = dive_core::eval::WorkControl::proceed(&*control);
        expired.load(Ordering::Relaxed)
    };
    let out = dive_explore::explore_with_control(
        &prepared.plan,
        &prepared.store,
        dive_explore::Config {
            opts,
            max_states: None,
            max_depth: None,
            workers,
            warn: options.eval.warnings,
            sample: None,
        },
        &poll,
        None,
        Some(&work),
    );
    let consulted = control.consulted.load(Ordering::Relaxed);
    (out, consulted)
}

#[test]
fn an_expiring_budget_never_leaves_a_violation_without_its_word() {
    for workers in [1, 4] {
        let (reference, consulted) = explore(workers, usize::MAX);
        assert!(
            matches!(
                reference.verdict,
                dive_explore::Verdict::InvariantViolated { .. }
            ),
            "{:?}",
            reference.verdict
        );
        let length = |out: &dive_explore::Outcome| match &out.trace {
            Some(Ok(states)) => states.len(),
            other => panic!("no word: {other:?}"),
        };
        assert_eq!(length(&reference), 4);
        let mut stopped = 0;
        for left in 0..=consulted {
            let (out, _) = explore(workers, left);
            match out.verdict {
                dive_explore::Verdict::Budget | dive_explore::Verdict::TraceBudget => {
                    assert!(out.trace.is_none(), "{workers} workers, {left}");
                    stopped += 1;
                }
                ref verdict => {
                    assert_eq!(verdict, &reference.verdict, "{workers} workers, {left}");
                    assert_eq!(length(&out), 4, "{workers} workers, {left}");
                }
            }
        }
        assert!(stopped > 0, "{workers} workers");
    }
}

/// The set that the compiler reports as searched in vain for an `ASSUME`, by
/// the name of the definition with that value for the evaluator that goes on.
fn searched(claim: &str) -> Option<&'static str> {
    let source = format!(
        r"---- MODULE B ----
EXTENDS Integers
VARIABLE x
F == [1..5 -> 1..121]
G == [1..5 -> 2..122]
No(S) == {{f \in S : f[1] > 200}} = {{}}
Any(S) == ~({{f \in S : f[1] < 200}} \subseteq {{}})
RECURSIVE Rec(_, _)
Rec(u, n) == IF n = 0 THEN No(G) \/ u ELSE Rec(u, n - 1)
ASSUME {claim}
Init == x = 0
Next == x' = x
====
"
    );
    let analysis = dive_sema::analyze_source("B.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let cfg = dive_config::parse("INIT Init\nNEXT Next\n")
        .into_config()
        .expect("config");
    let options = CheckOptions::dive(0);
    let control = dive_runtime::budget::EvaluationControl::new(
        &options.budget,
        dive_runtime::budget::Phase::Startup,
    )
    .expect("control");
    let binding = dive_model::BindOptions::dive();
    let model = dive_model::bind_for_core(ir, &cfg, &binding, true, control)
        .unwrap_or_else(|failure| panic!("{claim}: {}", failure.error));
    let opts = dive_core::Opts {
        search_limit: 1 << 12,
        ..dive_core::Opts::default()
    };
    let mut symmetry = super::Symmetry::default();
    let (_, plan, _) = super::compile_plan(&model, &model.ir, &options, opts, &mut symmetry, None)
        .unwrap_or_else(|r| panic!("{claim}: {:?}", r.verdict));
    let (_, set) = plan.startup_searched?;
    let named = |name: &&str| {
        let def = model.ir.root_def(name).expect("definition");
        let value = model.evaluator.precompute(def).expect("value");
        value.as_ref() == Some(&set)
    };
    Some(["F", "G"].into_iter().find(named).expect("F or G"))
}

/// Only the first search is reported, as the evaluator that goes on leaves
/// out only its own first one.
#[test]
fn the_compiler_reports_the_first_search_in_vain() {
    for (claim, set) in [
        ("No(F)", Some("F")),
        ("No(G)", Some("G")),
        ("{f \\in [1..5 -> 1..121] : f[1] > 200} = {}", Some("F")),
        ("No(F) \\/ No(G)", Some("F")),
        // `u` is not read before the search of `G`.
        ("LET u == No(F) IN IF No(G) THEN TRUE ELSE u", Some("G")),
        ("Any(F) /\\ No(F)", None),
        // Core evaluates the argument at the call, TLC after `No(G)`.
        ("Rec(No(F), 1)", None),
    ] {
        assert_eq!(searched(claim), set, "{claim}");
    }
}
