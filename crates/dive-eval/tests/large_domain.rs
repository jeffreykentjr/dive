//! The elements of a large domain are visited no more than an answer needs.
#![allow(clippy::expect_used, clippy::panic, reason = "functional assertions")]

use std::sync::Arc;

use dive_eval::{AssumptionOutcome, Evaluator, Model, Options};
use dive_ir::DefId;
use dive_value::Value;

fn evaluator(body: &str, opts: Options) -> (Evaluator, DefId) {
    let source = format!(
        "---- MODULE M ----\nEXTENDS Naturals, FiniteSets\nBreak == [1..5 -> 1..121]\n{body}\n====\n"
    );
    let analysis = dive_sema::analyze_source("M.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let assumption = ir.module(ir.root()).assumptions[0];
    let evaluator = Evaluator::new(Model::new(ir), opts).expect("valid model");
    (evaluator, assumption)
}

fn error(outcome: &AssumptionOutcome) -> &str {
    match outcome {
        AssumptionOutcome::Error { message, .. } => message,
        other => panic!("{other:?}"),
    }
}

/// A predicate that fails on one of the first numbers is reported without a
/// list of the others: here there is no memory for one.
#[test]
fn a_filter_of_a_large_interval_is_not_listed_before_its_predicate_fails() {
    let _none = dive_value::limit_memory(Arc::new(|_| false));
    for opts in [Options::tlc(), Options::dive()] {
        let (evaluator, _) = evaluator(
            r"ASSUME Cardinality({i \in 1..16777217 : i > 9 /\ i.a = 1}) = 0",
            opts,
        );
        let outcome = evaluator.check_assumptions(|_| false);
        let message = error(&outcome);
        assert!(message.contains("non-record value 10"), "{message}");
    }
}

/// The elements that a filter keeps are counted as it goes: this one runs out
/// of memory before its predicate fails on the last number.
#[test]
fn a_filter_of_a_large_interval_asks_for_what_it_keeps() {
    let _none = dive_value::limit_memory(Arc::new(|_| false));
    for opts in [Options::tlc(), Options::dive()] {
        let (evaluator, _) = evaluator(
            r"ASSUME Cardinality({i \in 1..16777217 : i < 16777217 \/ i.a = 1}) = 0",
            opts,
        );
        let outcome = evaluator.check_assumptions(|_| false);
        let message = error(&outcome);
        assert!(!message.contains("non-record value"), "{message}");
        assert!(message.contains("memory"), "{message}");
    }
}

/// The set `[1..5 -> lo..hi]`.
fn functions(lo: i64, hi: i64, opts: &Options) -> Value {
    let interval = |lo: i64, hi: i64| Value::interval(lo.into(), hi.into(), opts.ctx);
    Value::fcn_set(interval(1, 5), interval(lo, hi), opts.ctx)
}

/// A search that Core has made is left out once, in the assumption it was
/// made for and for the set it was made in.
#[test]
fn a_search_made_already_is_not_repeated() {
    let fails = "ASSUME {B \\in Break : B[1].a = 1} = {}";
    let found = |searched: fn(DefId, &Options) -> Option<(DefId, Value)>| {
        let opts = Options::dive();
        let (evaluator, at) = evaluator(fails, opts);
        let outcome = evaluator.check_assumptions_after(|_| false, searched(at, &opts));
        let first = error(&outcome).to_owned();
        let again = error(&evaluator.check_assumptions(|_| false)).to_owned();
        assert!(again.contains("non-record value 1"), "{again}");
        first
    };
    let skipped = found(|at, opts| Some((at, functions(1, 121, opts))));
    assert!(skipped.contains("has 25937424601 elements"), "{skipped}");
    for other in [
        found(|_, _| None),
        // Another set of the same size.
        found(|at, opts| Some((at, functions(2, 122, opts)))),
        found(|at, opts| Some((DefId(at.0 + 1), functions(1, 121, opts)))),
    ] {
        assert!(other.contains("non-record value 1"), "{other}");
    }
}
