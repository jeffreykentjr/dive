//! `--strategy smt` up to the solver: the request rules, and lowering and
//! encoding a source model.

#![allow(
    clippy::panic,
    reason = "test code: a failed expectation fails the test"
)]

use std::path::PathBuf;

use dive_api::symbolic::{self, CheckRequest, InputFormat, Profile, Strategy};
use dive_smt::Question;

const SOURCE: &str = r"---- MODULE Ladder ----
EXTENDS Naturals
VARIABLE rung
Init == rung = 0
Next == rung < 3 /\ rung' = rung + 1
Low == rung < 2
====
";

fn obligations(source: &str, cfg: &str, bound: u32) -> Vec<(Question, usize)> {
    let analysis = dive_api::dive_sema::analyze_source(
        "Ladder.tla",
        source,
        &dive_api::dive_sema::Options::default(),
    );
    let input = symbolic::export(&analysis, cfg, InputFormat::Safety, Profile::Default)
        .unwrap_or_else(|error| panic!("{}", error.message()));
    let system = dive_symbolic::lower::lower(&input)
        .unwrap_or_else(|unsupported| panic!("{}", unsupported.detail));
    dive_smt::bounded(&system, bound)
        .unwrap_or_else(|error| panic!("{error}"))
        .checks
        .iter()
        .map(|check| (check.question.clone(), check.step))
        .collect()
}

#[test]
fn a_source_violation_and_deadlock_are_asked_at_their_depths() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Low\n";
    assert_eq!(obligations(SOURCE, cfg, 1), []);
    assert_eq!(
        obligations(SOURCE, cfg, 3),
        [
            (Question::Violation("Low".to_owned()), 2),
            (Question::Violation("Low".to_owned()), 3),
            (Question::Deadlock, 3),
        ]
    );
}

#[test]
fn smt_takes_one_bound_or_induction_and_only_smt_takes_a_solver() {
    let request = |strategy| {
        CheckRequest::new(PathBuf::from("M.tla"), PathBuf::from("M.cfg"), strategy)
            .validate()
            .map_err(|error| error.to_string())
    };
    assert_eq!(request(Strategy::smt(Some(3), None)), Ok(()));
    assert_eq!(
        request(Strategy::smt(None, Some(PathBuf::from("z3")))).err(),
        Some("smt requires one nonnegative --path-bound or --prove-inductive".to_owned())
    );
}

/// The transition form follows dive's default profile, where the two differ
/// in the value of an expression (D-063), so it never answers for TLC's.
#[test]
fn smt_refuses_the_tlc_profile_by_name() {
    let analysis = dive_api::dive_sema::analyze_source(
        "Ladder.tla",
        SOURCE,
        &dive_api::dive_sema::Options::default(),
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Low\n";
    let refused = |profile| {
        let input = symbolic::export(&analysis, cfg, InputFormat::Safety, profile)
            .unwrap_or_else(|error| panic!("{}", error.message()));
        dive_symbolic::lower::lower(&input)
            .err()
            .map(|unsupported| unsupported.detail)
    };
    assert_eq!(refused(Profile::Default), None);
    assert_eq!(
        refused(Profile::Tlc),
        Some("the TLC-compatible profile".to_owned())
    );

    // The TLC golden of this model is a violation that dive does not have.
    let model = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/except-lexical-at/specifications/AtLet");
    let mut request = CheckRequest::new(
        model.join("AtLet.tla"),
        model.join("AtLet.cfg"),
        Strategy::smt(Some(1), None),
    );
    request.compat_tlc = true;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()));
    let told = format!("{outcome:?} {rows:?}");
    assert!(told.contains("smt: the TLC-compatible profile"), "{told}");
}

/// TLC exits 75 on the first group. An ordinary empty set map has no
/// membership type check, even if its body constructs the same record.
#[test]
fn empty_products_still_check_the_kind_of_the_candidate() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Low\n";
    for (predicate, faults) in [
        (r"rung \notin [a : {}]", true),
        (r"rung \notin ({} \X {rung})", true),
        (r"<<rung>> \notin [a : {}]", true),
        (r"[a |-> rung] \notin ({} \X {rung})", true),
        (r"{rung} \ [a : {}] = {rung}", true),
        (r"rung \notin (IF rung = 0 THEN [a : {}] ELSE {})", true),
        (r#"<<rung,rung>> \notin ({"a"} \X {})"#, true),
        (
            r#"[a |-> rung,b |-> rung] \notin [a : {"a"}, b : {}]"#,
            true,
        ),
        (r"rung \notin UNION {[a : {}]}", true),
        (r"{rung} \cap [a : {}] = {}", true),
        (r"({} \X {1}) \cap {rung} = {}", true),
        (r#"<<rung,rung>> \notin ({} \X {"a"})"#, false),
        (
            r#"[a |-> rung,b |-> rung] \notin [a : {}, b : {"a"}]"#,
            false,
        ),
        (r"[i \in {2} |-> rung] \notin ({} \X {1})", false),
        (r"rung \notin {[a |-> y] : y \in {}}", false),
        (r"rung \notin {<<y, rung>> : y \in {}}", false),
        (r"[a |-> rung] \notin [a : {}]", false),
        (r"<<rung, rung>> \notin ({} \X {rung})", false),
        (r"<<rung, rung>> \notin ({} \X Nat)", false),
        (r"rung \notin (IF rung = 1 THEN [a : {}] ELSE {})", false),
    ] {
        let source = SOURCE.replace("rung < 2", predicate);
        let checks = obligations(&source, cfg, 0);
        if faults {
            assert!(checks.contains(&(Question::Fault, 0)), "{predicate}");
        } else {
            assert!(checks.is_empty(), "{predicate}: {checks:?}");
        }
    }
}

/// TLC takes the integers of a set in ascending order and stops at the first
/// that decides a quantifier. An error counts only at a member it reaches.
/// TLC's exit is 0 or 12 where the second column is false, and 75 where it is
/// true, except in the last four rows, whose order is not modeled.
#[test]
fn a_quantifier_stops_at_the_member_that_decides_it() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Low\n";
    for (predicate, faults) in [
        (r"\E z \in {1, 2} : z = 1 \/ 1 \div 0 = rung", false),
        (r"\E z \in {2, 1} : z = 1 \/ 1 \div 0 = rung", false),
        (r"\E z \in 1..3 : z = 2 \/ 1 \div (z - 3) = rung", false),
        // The condition of this error, `1 \notin DOMAIN rung`, is one itself.
        (r"\E z \in {1, 2} : z = 1 \/ rung[1] = 1", false),
        (r"\E z \in {1, 2} : z = 2 \/ rung[1] = 1", true),
        (r"\E z \in {2} \cup {1} : z = 1 \/ 1 \div 0 = rung", false),
        (
            r"\E z \in {k \in 0..3 : k # 1} : z < 3 \/ 1 \div 0 = rung",
            false,
        ),
        (
            r"\A z \in {1, 2} : IF z = 1 THEN rung = 0 ELSE 1 \div rung = 1",
            true,
        ),
        (
            r"\A z \in {1, 2} : IF z = 1 THEN rung # 0 ELSE 1 \div rung = 1",
            false,
        ),
        (r"\E z \in {1, 2} : z = 2 \/ 1 \div 0 = rung", true),
        (r"\E z \in 1..3 : z = 2 \/ 1 \div (z - 1) = rung", true),
        (r"\E z \in {1, 2} : z = 3 \/ 1 \div 0 = rung", true),
        // The member that would decide fails itself.
        (r"\E z \in {1, 2} : 1 \div 0 = rung", true),
        // `y` varies fastest, so (2, 1) is read before (1, 2).
        (
            r"\E y, z \in {1, 2} : (y = 1 /\ z = 2) \/ 1 \div (y - 2) = rung",
            true,
        ),
        // No order is read for these elements, and no error is possible.
        (
            r#"\E z \in {"a", "b"} : rung # 0 /\ 1 \div rung = 1"#,
            false,
        ),
        (r"\A z \in {{2}, {0, 1}} : rung = 0 \/ 1 \div 0 = 1", false),
        // Answered by TLC, refused here.
        (r"\E y, z \in {1, 2} : y = 1 \/ 1 \div 0 = rung", true),
        (r#"\E z \in {"a", "b"} : z = "a" \/ 1 \div 0 = rung"#, true),
        (r"\E z \in {{1}, {2}} : z = {1} \/ 1 \div 0 = rung", true),
        (
            r"\E z \in UNION {{1}, {2}} : z = 1 \/ 1 \div 0 = rung",
            true,
        ),
    ] {
        let source = SOURCE
            .replace("Naturals", "Integers")
            .replace("rung < 2", predicate);
        let checks = obligations(&source, cfg, 0);
        assert_eq!(
            checks.contains(&(Question::Fault, 0)),
            faults,
            "{predicate}: {checks:?}"
        );
    }
}

#[test]
fn guidance_requires_one_bounded_smt_question() -> Result<(), symbolic::UsageError> {
    let mut r = CheckRequest::new("M.tla".into(), "M.cfg".into(), Strategy::Symbolic);
    r.guidance.set_transition("0->0")?;
    assert!(r.validate().is_err());
    r.guidance.set_transition("")?;
    r.validate()?;
    r.guidance.set_invariant("1->state0")?;
    r.strategy = Strategy::smt(None, None);
    r.mode = symbolic::Mode::ProveInductive;
    assert!(r.validate().is_err());
    r.mode = symbolic::Mode::Search;
    r.strategy = Strategy::smt(Some(1), None);
    r.validate()
}

#[test]
fn grouped_integer_choices_do_not_need_a_finite_enumeration() {
    let source = SOURCE
        .replace("EXTENDS Naturals", "EXTENDS Integers")
        .replace(
            "rung < 3 /\\ rung' = rung + 1",
            r"\E i,j \in Nat : i+j=rung /\ rung'=j",
        )
        .replace("rung < 2", r"\E a \in Int, b \in Nat : a+b = rung");
    assert!(source.contains("i+j=rung"));
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Low\n";
    let queries = obligations(&source, cfg, 1);
    assert!(queries.contains(&(Question::Violation("Low".to_owned()), 1)));
    assert!(queries.contains(&(Question::Deadlock, 0)));
    assert!(
        !queries.iter().any(|(q, _)| *q == Question::Fault),
        "{queries:?}"
    );
}
