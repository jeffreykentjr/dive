//! The permitted internal dependency graph between `dive-*` crates.
//!
//! This encodes the charter's dependency structure: syntax feeds semantics,
//! semantics feeds the IR, every backend consumes the IR, and `dive-value` /
//! `dive-eval` underlie checking, liveness, simulation and trace validation.
//! In particular `dive-trace` may not depend on `dive-runtime`,
//! `dive-liveness`, `dive-sim` or `dive-store`, so the trace validator stays a genuine second
//! check. `dive-model`, the binding stage, sits between the evaluator and
//! every backend (ADR 0013 §8). `dive-trace` shares the core evaluator,
//! including its `ENABLED` search (ADR 0103). `dive-symbolic` reaches only
//! `dive-bdd` and the IR, so its results owe nothing to the evaluator, the
//! checkers or the validator that replays its counterexamples (ADR 0168).
//! Changing this table is an
//! architectural decision: record an ADR.

/// `(crate, internal crates it may depend on directly)`.
pub const ALLOWED: &[(&str, &[&str])] = &[
    ("dive-syntax", &[]),
    ("dive-sema", &["dive-syntax"]),
    ("dive-ir", &["dive-syntax", "dive-sema"]),
    ("dive-value", &[]),
    // Decision diagrams for the symbolic checker: a leaf (ADR 0167).
    ("dive-bdd", &[]),
    // The symbolic engine: pure, on the diagrams and the IR alone (ADR 0168).
    ("dive-symbolic", &["dive-bdd", "dive-ir"]),
    // The SMT backend: script bytes out, answer bytes in (ADR 0181).
    ("dive-smt", &["dive-symbolic", "dive-ir"]),
    ("dive-config", &["dive-syntax", "dive-value"]),
    ("dive-eval", &["dive-ir", "dive-value"]),
    ("dive-stdlib", &["dive-ir", "dive-value", "dive-eval"]),
    ("dive-store", &["dive-value"]),
    // The binding stage, `SpecProcessor` (ADR 0013 §8; open question 11).
    (
        "dive-model",
        &[
            "dive-ir",
            "dive-value",
            "dive-config",
            "dive-eval",
            "dive-stdlib",
        ],
    ),
    // The run contract every engine shares: options, budgets, results,
    // capture evidence and checkpoint framing (ADR 0155).
    (
        "dive-runtime",
        &[
            "dive-ir",
            "dive-value",
            "dive-eval",
            "dive-stdlib",
            "dive-config",
            "dive-model",
            "dive-store",
        ],
    ),
    (
        "dive-liveness",
        &[
            "dive-ir",
            "dive-value",
            "dive-eval",
            "dive-stdlib",
            "dive-config",
            "dive-model",
            "dive-runtime",
        ],
    ),
    (
        "dive-sim",
        &[
            "dive-ir",
            "dive-value",
            "dive-eval",
            "dive-stdlib",
            "dive-config",
            "dive-model",
        ],
    ),
    (
        "dive-trace",
        &[
            "dive-ir",
            "dive-value",
            "dive-eval",
            "dive-stdlib",
            "dive-config",
            "dive-model",
        ],
    ),
    ("dive-pluscal", &["dive-syntax", "dive-sema"]),
    // The new execution core (ADR 0117). `dive-value` only at the binder
    // boundary, to convert startup constants of the reference binder.
    ("dive-core", &["dive-ir", "dive-config", "dive-value"]),
    ("dive-explore", &["dive-core", "dive-store"]),
    (
        "dive-api",
        &[
            "dive-syntax",
            "dive-sema",
            "dive-ir",
            "dive-value",
            "dive-eval",
            "dive-stdlib",
            "dive-config",
            "dive-model",
            "dive-store",
            "dive-runtime",
            "dive-liveness",
            "dive-sim",
            "dive-trace",
            "dive-pluscal",
            "dive-core",
            "dive-explore",
            "dive-symbolic",
            "dive-smt",
        ],
    ),
    ("dive-cli", &["dive-api", "dive-conformance"]),
    (
        "dive-conformance",
        &["dive-api", "dive-value", "dive-config", "dive-trace"],
    ),
    ("dive-bench", &["dive-api", "dive-conformance"]),
];

#[cfg(test)]
mod tests {
    use super::ALLOWED;
    use std::collections::{BTreeMap, BTreeSet};

    fn graph() -> BTreeMap<&'static str, &'static [&'static str]> {
        ALLOWED.iter().copied().collect()
    }

    #[test]
    fn every_edge_targets_a_listed_crate() {
        let g = graph();
        for (name, deps) in ALLOWED {
            for dep in *deps {
                assert!(
                    g.contains_key(dep),
                    "{name} -> {dep} names an unlisted crate"
                );
            }
        }
    }

    #[test]
    fn permitted_graph_is_acyclic() {
        fn visit(
            n: &'static str,
            g: &BTreeMap<&'static str, &'static [&'static str]>,
            stack: &mut Vec<&'static str>,
            done: &mut BTreeSet<&'static str>,
        ) {
            if done.contains(n) {
                return;
            }
            assert!(!stack.contains(&n), "cycle: {stack:?} -> {n}");
            stack.push(n);
            for d in g.get(n).copied().unwrap_or_default() {
                visit(d, g, stack, done);
            }
            stack.pop();
            done.insert(n);
        }
        let g = graph();
        let mut done = BTreeSet::new();
        for n in g.keys() {
            visit(n, &g, &mut Vec::new(), &mut done);
        }
    }

    #[test]
    fn trace_validator_is_independent_of_checker() {
        let g = graph();
        let trace = g.get("dive-trace").copied().unwrap_or_default();
        for forbidden in ["dive-runtime", "dive-liveness", "dive-sim", "dive-store"] {
            assert!(
                !trace.contains(&forbidden),
                "dive-trace may not depend on {forbidden}"
            );
        }
    }

    #[test]
    fn symbolic_engine_is_independent_of_checker_and_validator() {
        let g = graph();
        let mut reached = BTreeSet::new();
        let mut pending = vec!["dive-symbolic"];
        while let Some(krate) = pending.pop() {
            for dep in g.get(krate).copied().unwrap_or_default() {
                if reached.insert(*dep) {
                    pending.push(*dep);
                }
            }
        }
        assert!(reached.contains("dive-bdd") && reached.contains("dive-ir"));
        for forbidden in [
            "dive-trace",
            "dive-runtime",
            "dive-core",
            "dive-explore",
            "dive-eval",
            "dive-model",
            "dive-value",
            "dive-config",
            "dive-api",
        ] {
            assert!(
                !reached.contains(forbidden),
                "dive-symbolic may not reach {forbidden}"
            );
        }
    }
}
