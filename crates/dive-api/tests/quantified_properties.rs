//! `PROPERTY \A i \in S : P(i)` is one check for each `i`, of the kind `P(i)`
//! is: an initial predicate, an invariant or a step property. TLC gives the
//! exit codes below; each form that holds has a twin that fails.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use crate::core_final;

use dive_api::ExitConvention;
use dive_runtime::CheckOptions;

/// `x` cycles through 0, 1, 2 and 3.
fn check(body: &str, exit: u8) {
    let source = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\n\
         ---- MODULE Abs ----\nEXTENDS Integers\nCONSTANT K\nVARIABLE y\nBox == [](y < K)\n\
         All == \\A i \\in 1..2 : [](y < i + K)\n====\n\
         J(k) == INSTANCE Abs WITH y <- x, K <- k\n\
         Init == x = 0\nNext == x' = (x + 1) % 4\nSpec == Init /\\ [][Next]_x\n{body}\n====\n"
    );
    let cfg = "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
        for workers in [1, 4] {
            let options = CheckOptions {
                workers,
                ..options.clone()
            };
            let report = core_final::run(&source, cfg, &options);
            let json = report.to_json();
            assert_eq!(
                report.exit_code_for(ExitConvention::Tlc),
                exit,
                "{body}: {json}"
            );
            if exit != 0 {
                assert_eq!(
                    json["counterexample"]["validation"], "valid",
                    "{body}: {json}"
                );
            }
        }
    }
}

#[test]
fn initial_predicates() {
    check("P == \\A i \\in 1..2 : x < i + 4", 0);
    check("P == \\A i \\in 0..2 : x # 2 - i", 13);
    check("P == x < 5 /\\ \\A i \\in 1..2 : x < i", 0);
    check("P == x < 5 /\\ \\A i \\in 1..2 : x = i - 1", 13);
    check("All(n) == \\A i \\in 1..2 : x < n + i\nP == All(5)", 0);
    check("All(n) == \\A i \\in 1..2 : x > n - i\nP == All(1)", 13);
}

#[test]
fn invariants() {
    check("P == \\A i \\in 4..6 : [](x # i)", 0);
    check("P == \\A i \\in 2..5 : [](x # i)", 12);
    check(
        "P == \\A i \\in 1..2 : \\A j \\in {i} : [](x < i + j + 2)",
        0,
    );
    check("P == \\A i \\in 1..2 : \\A j \\in {i} : [](x < i + j)", 12);
    check(
        "P == \\A <<i, j>> \\in {<<1, 4>>, <<2, 5>>} : [](x < i + j)",
        0,
    );
    check(
        "P == \\A <<i, j>> \\in {<<1, 4>>, <<2, 3>>} : [](x < j)",
        12,
    );
    check("P == \\A f \\in [0..3 -> 0..1] : [](f[x] < 2)", 0);
    check("P == \\A f \\in [0..3 -> 0..1] : [](f[x] < 1)", 12);
    check("P == \\A i \\in 1..4 : [](ENABLED (x' = i /\\ x < 9))", 0);
    check("P == \\A i \\in 1..4 : [](ENABLED (x' = i /\\ x < i))", 12);
}

#[test]
fn step_properties() {
    check("P == \\A i \\in 1..2 : [][(x + i)' < 6]_x", 0);
    check("P == \\A i \\in 1..2 : [][(x + i)' < 5]_x", 13);
    check("P == \\A i \\in 1..2 : [][x' < 4]_<<x, i>>", 0);
    check("P == \\A i \\in 1..2 : [][x' < 3]_<<x, i>>", 13);
    check("P == \\A i \\in 1..2 : x < i /\\ [][x' < i + 4]_x", 0);
    check("P == \\A i \\in 1..2 : x < i /\\ [][x' # i]_x", 13);
}

/// A recursive definition reads the parameter of its copy, also under a prime.
#[test]
fn recursive_definitions() {
    let f = "LET RECURSIVE F(_)\n  F(n) == IF n = 0 THEN i ELSE F(n - 1) + 1 IN F";
    check(&format!("P == \\A i \\in 1..2 : []({f}(x) < 6)"), 0);
    check(&format!("P == \\A i \\in 1..2 : []({f}(x) < 5)"), 12);
    check(&format!("P == \\A i \\in 1..2 : [][{f}(x') < 6]_x"), 0);
    check(&format!("P == \\A i \\in 1..2 : [][{f}(x') < 5]_x"), 13);
}

#[test]
fn instances() {
    check("P == J(3)!All", 0);
    check("P == J(2)!All", 12);
    check("P == \\A i \\in 4..5 : J(i)!Box", 0);
    check("P == \\A i \\in 3..5 : J(i)!Box", 12);
}
