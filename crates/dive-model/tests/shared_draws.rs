//! A `LET` name of an action that draws stays a name when splitting would
//! inline it more than once (D-050, issue #2987). Every other next-state
//! relation splits as under `--compat=tlc`.
#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "real source binding fixtures"
)]

use std::sync::Arc;

use dive_model::{BindOptions, bind};

/// The labels of the actions that `next` splits into.
fn labels(next: &str, options: &BindOptions) -> Vec<String> {
    let source = format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANTS N, K\nVARIABLE x\n\
         Random == RandomElement(1..3)\nOne == 1\nTwo == 2\nFive == 5\n\
         Draw(k) == LET A == x' = RandomElement(1..k) IN A\n\
         Init == x = 0\nNext == {next}\n====\n"
    );
    let analysis = dive_sema::analyze_source("M.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let config = dive_config::parse(
        "INIT Init\nNEXT Next\nCONSTANTS\nN = 2\nK <- Random\nOne <- Random\nTwo <- Five\n",
    )
    .into_config()
    .expect("config");
    bind(ir, &config, options)
        .unwrap_or_else(|error| panic!("{next}: {error}"))
        .actions
        .iter()
        .map(|action| action.label().to_owned())
        .collect()
}

#[test]
fn only_a_repeated_action_name_that_draws_is_not_inlined() {
    const DRAW: &str = "x' = RandomElement(1..3)";
    let mut wrong = Vec::new();
    for (next, action, kept) in [
        ("LET A == @ IN A \\/ A", DRAW, true),
        ("LET A == @ IN \\E k \\in {1, 2} : A", DRAW, true),
        ("LET A == @ C(k) == A IN C(1) \\/ C(2)", DRAW, true),
        ("LET A == @ B == A IN B \\/ A", DRAW, true),
        // A use that the split does not inline.
        ("LET A == @ IN A \\/ (x' = 2 /\\ ~A)", DRAW, true),
        ("LET A == @ B == ~A IN A \\/ (x' = 2 /\\ B)", DRAW, true),
        ("LET A == @ C(k) == A IN C(1) \\/ ~C(1)", DRAW, true),
        ("LET A == @ B == ~A IN A", DRAW, false),
        ("LET A == @ IN A \\/ (x' = 2 /\\ ~A)", "x' = 1", false),
        // A draw that the configuration puts in place of a name.
        ("LET A == @ IN A \\/ A", "x' = K", true),
        ("LET A == @ IN A \\/ A", "x' = One", true),
        ("LET A == @ IN A \\/ A", "PrintT(N) /\\ x' = Two", false),
        ("LET A == @ IN A \\/ A", "PrintT(N) /\\ x' = x + N", false),
        ("LET A == @ IN A", DRAW, false),
        ("LET A == @ IN A \\/ x' = 0", DRAW, false),
        ("\\E k \\in {1, 2} : LET A == @ IN A", DRAW, false),
        ("Draw(1) \\/ Draw(2)", DRAW, false),
        ("LET A == @ IN A \\/ A", "x' = x + 1", false),
        ("LET A == @ IN \\E k \\in {1, 2} : A", "x' = x + 1", false),
        ("LET A == @ IN A \\/ A", "PrintT(x) /\\ x' = x + 1", false),
        ("LET A == @ IN A \\/ A", "x' = 1 \\/ x' = 2", false),
    ] {
        let next = next.replace('@', action);
        let (dive, tlc) = (
            labels(&next, &BindOptions::dive()),
            labels(&next, &BindOptions::tlc()),
        );
        if dive.len() != tlc.len() || (dive != tlc) != kept {
            wrong.push(format!("{next}: {dive:?} {tlc:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
