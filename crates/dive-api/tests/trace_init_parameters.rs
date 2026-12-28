//! Replay decides an `Init` whose operators assign through their parameters.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]
use dive_api::trace::{Check, Ending, SpecModel, TraceDoc, TraceOptions, Validation};
use serde_json::json;

/// A name, `Init` with the definitions it uses, and the initial states
/// `(x, y)` that the pinned TLC finds.
type Case = (&'static str, &'static str, &'static [(i64, i64)]);

const CASES: &[Case] = &[
    (
        "recursive",
        "RECURSIVE A(_, _, _)\nA(k, p, q) == IF k = 0 THEN q = 1 /\\ p = 2 ELSE A(k - 1, p, q)\n\
         Init == A(2, y, x)",
        &[(1, 2)],
    ),
    (
        "swapped",
        "RECURSIVE A(_, _, _)\nA(k, p, q) == IF k = 0 THEN q = 1 /\\ p = 2 ELSE A(k - 1, q, p)\n\
         Init == A(1, y, x)",
        &[(2, 1)],
    ),
    (
        "alternatives",
        "RECURSIVE A(_, _, _)\nA(k, p, q) == (q = k /\\ p = 3 - k) \\/ (k > 0 /\\ A(k - 1, p, q))\n\
         Init == A(2, y, x)",
        &[(0, 3), (1, 2), (2, 1)],
    ),
    (
        "membership",
        "RECURSIVE A(_, _, _)\nA(k, p, q) == q \\in {0, 2} /\\ p \\in {q, 3}\nInit == A(1, y, x)",
        &[(0, 0), (0, 3), (2, 2), (2, 3)],
    ),
    (
        "case",
        "RECURSIVE A(_, _, _)\nA(k, p, q) == CASE k = 0 -> q = 1 /\\ p = 2\n\
         \x20 [] k > 0 -> A(k - 1, p, q)\nInit == A(1, y, x)",
        &[(1, 2)],
    ),
    (
        "never",
        "RECURSIVE A(_, _, _)\nA(k, p, q) == IF k = 0 THEN q = 1 /\\ p = 2 /\\ FALSE\n\
         \x20 ELSE A(k - 1, p, q)\nInit == A(1, y, x) \\/ (x = 3 /\\ y = 3)",
        &[(3, 3)],
    ),
    (
        "not recursive",
        "A(k, p, q) == IF k = 0 THEN q = 1 /\\ p = 2 ELSE q = 2 /\\ p = 1\n\
         Init == A(1, y, x) \\/ A(0, y, x)",
        &[(1, 2), (2, 1)],
    ),
    (
        "local operator",
        "A(p, q) == LET B(r) == r = 2 /\\ q = 1 IN B(p) \\/ (p = 0 /\\ q = 0)\nInit == A(y, x)",
        &[(0, 0), (1, 2)],
    ),
    (
        "operator argument",
        "Do(F(_), r) == F(r)\nA(p, q) == Do(LAMBDA r : IF TRUE THEN r = 2 /\\ q = 1 ELSE FALSE, p)\n\
         \x20 \\/ (p = 0 /\\ q = 0)\nInit == A(y, x)",
        &[(0, 0), (1, 2)],
    ),
];

#[test]
fn init_through_parameters_admits_exactly_tlcs_states() {
    for (name, body, initial) in CASES {
        let source = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\n{body}\n\
             Next == UNCHANGED <<x, y>>\nInv == x > 9\n====\n"
        );
        for compat_tlc in [false, true] {
            let options = TraceOptions {
                compat_tlc,
                ..TraceOptions::default()
            };
            let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
            let model = SpecModel::from_source("M.tla", &source, cfg, &options).expect("model");
            for (x, y) in (0..4).flat_map(|x| (0..4).map(move |y| (x, y))) {
                let trace = TraceDoc::behavior(vec![json!({"x": x, "y": y})])
                    .expect("trace")
                    .with_ending(Ending::Invariant("Inv".into()));
                let validation = model.validate(&trace).validation;
                let at = format!("{name} ({x}, {y}) tlc={compat_tlc}: {validation:?}");
                if initial.contains(&(x, y)) {
                    assert_eq!(validation, Validation::Valid, "{at}");
                } else {
                    assert!(
                        matches!(&validation, Validation::Invalid(f) if f.check == Check::Init),
                        "{at}"
                    );
                }
            }
        }
    }
}
