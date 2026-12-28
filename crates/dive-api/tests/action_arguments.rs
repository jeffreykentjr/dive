//! Actions passed to operators that apply fairness, `[A]_v`, `<<A>>_v` or
//! `ENABLED` to them, and actions held in a record or tuple (D-088).
//!
//! TLC's exits on `WRITTEN`, where the action stands in its place, are the
//! expected ones. TLC gives them on `PASSED` too and fails on `HELD`.
#![allow(clippy::expect_used, reason = "fixed test specifications")]

use dive_api::ExitConvention;
use dive_runtime::CheckOptions;

use crate::{core_final, refused};

const HEAD: &str = r"---- MODULE Passed ----
EXTENDS Naturals
---- MODULE Inner ----
EXTENDS Naturals
VARIABLES v, w
Always(A) == [][A]_<<v, w>>
Weak(A) == WF_<<v, w>>(A)
Often(A) == []<><<A>>_w
Possible(A) == []<>ENABLED A
Guard(A) == [](v = 0 => ENABLED A)
====
VARIABLES x, y
I == INSTANCE Inner WITH v <- x, w <- y
K(p, q) == INSTANCE Inner WITH v <- p, w <- q
Flip == y' = 1 - y /\ x' = x
Step == x' = 1 - x /\ y' = x
Never == x' = 0 /\ x' = 1 /\ y' = y
Weak(A) == WF_y(A)
Strong(A) == SF_y(A)
Often(A) == []<><<A>>_y
Always(A) == [][A]_<<x, y>>
Eventually(A) == <>[][A]_<<x, y>>
Possible(A) == []<>ENABLED A
Guard(A) == [](x = 0 => ENABLED A)
AlwaysOne(Z(_)) == Always(Z(1))
Through(A) == Strong(A)
Settles(p) == []p
Both(A, s) == WF_s(A /\ x = 0)
Init == x = 0 /\ y = 0
Next == Step
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
";

/// The property, the same one with its action in place, and TLC's exit on
/// both.
const PASSED: [(&str, &str, u8); 19] = [
    ("Weak(Flip)", "WF_y(Flip)", 13),
    ("Weak(Step)", "WF_y(Step)", 0),
    ("Weak(y' = 1 - y /\\ x' = x)", "WF_y(Flip)", 13),
    ("Strong(Flip)", "SF_y(Flip)", 13),
    ("Through(Flip)", "SF_y(Flip)", 13),
    ("Often(Step)", "[]<><<Step>>_y", 0),
    ("Often(Flip)", "[]<><<Flip>>_y", 13),
    ("Always(Step)", "[][Step]_<<x, y>>", 0),
    ("Always(Flip)", "[][Flip]_<<x, y>>", 13),
    ("Settles(x = 0)", "[](x = 0)", 12),
    ("Settles(x < 2)", "[](x < 2)", 0),
    ("Eventually(Step)", "<>[][Step]_<<x, y>>", 0),
    ("Eventually(Flip)", "<>[][Flip]_<<x, y>>", 13),
    ("Possible(Flip)", "[]<>ENABLED Flip", 0),
    ("Possible(Never)", "[]<>ENABLED Never", 13),
    ("LET A == Flip IN Weak(A)", "WF_y(Flip)", 13),
    ("Both(Flip, y)", "WF_y(Flip /\\ x = 0)", 0),
    ("I!Possible(Flip)", "[]<>ENABLED Flip", 0),
    ("I!Possible(Never)", "[]<>ENABLED Never", 13),
];

/// Properties that TLC cannot evaluate, and the same one with its action in
/// place.
const HELD: [(&str, &str, u8); 7] = [
    ("[]<>ENABLED ([step |-> Flip].step)", "[]<>ENABLED Flip", 0),
    (
        "[]<>ENABLED ([step |-> Never].step)",
        "[]<>ENABLED Never",
        13,
    ),
    ("[]<>ENABLED (<<x, Flip>>[2])", "[]<>ENABLED Flip", 0),
    ("[]<>ENABLED (<<x, Never>>[2])", "[]<>ENABLED Never", 13),
    ("WF_y([step |-> Flip].step)", "WF_y(Flip)", 13),
    ("Weak([step |-> Flip].step)", "WF_y(Flip)", 13),
    (
        "[]<>ENABLED ([a |-> [step |-> Never]].a.step)",
        "[]<>ENABLED Never",
        13,
    ),
];

/// The exit code TLC uses for the report on `property`, which must name it
/// with a validated counterexample if it is violated, or the refusal.
fn exit(property: &str, options: &CheckOptions) -> Result<u8, (u8, serde_json::Value)> {
    let source = format!("{HEAD}P == {property}\n====\n");
    let config = "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    let report = core_final::run(&source, config, options);
    let json = report.to_json();
    if report.verdict() == "unsupported" {
        return Err((report.exit_code(), json));
    }
    let code = report.exit_code_for(ExitConvention::Tlc);
    if code != 0 {
        // An invariant or action property that an operator gives is reported
        // under the name of its body.
        let name = match property.split_once('(') {
            Some(("Always", _)) => "Always",
            Some(("Settles", _)) => "p",
            _ => "P",
        };
        assert_eq!(json["property"], name, "{property}: {json:#}");
        assert_eq!(json["counterexample"]["validation"], "valid", "{property}");
    }
    Ok(code)
}

/// Held actions beside other parts, and under `ENABLED` in an initial
/// predicate, an invariant and an action property, each with the same formula
/// that has its action in place and TLC's exit on that one.
const POSITIONS: [(&str, &str, u8); 24] = [
    (
        "[]<>ENABLED ([a |-> Flip, b |-> Never].a)",
        "[]<>ENABLED Flip",
        0,
    ),
    (
        "[]<>ENABLED ([a |-> Flip, b |-> Never].b)",
        "[]<>ENABLED Never",
        13,
    ),
    ("WF_y(<<Step, Flip>>[2])", "WF_y(Flip)", 13),
    (
        "[]<>ENABLED ([[a |-> FALSE] EXCEPT !.a = Flip].a)",
        "[]<>ENABLED Flip",
        0,
    ),
    (
        "[]<>ENABLED ([[a |-> TRUE] EXCEPT !.a = Never].a)",
        "[]<>ENABLED Never",
        13,
    ),
    (
        "[]<>ENABLED ([[a |-> Flip, b |-> Never] EXCEPT !.b = Step].a)",
        "[]<>ENABLED Flip",
        0,
    ),
    (
        "[]<>ENABLED (x' \\in 0..1 /\\ <<y' = 1, y' = 0 /\\ x = 0>>[x' + 1])",
        "[]<>ENABLED Flip",
        0,
    ),
    ("ENABLED ([a |-> Flip].a)", "ENABLED Flip", 0),
    ("ENABLED ([a |-> Never].a)", "ENABLED Never", 13),
    ("[]ENABLED ([a |-> Flip].a)", "[]ENABLED Flip", 0),
    ("[]ENABLED ([a |-> Never].a)", "[]ENABLED Never", 12),
    (
        "[]ENABLED ([n |-> x, a |-> Flip, b |-> Never].a)",
        "[]ENABLED Flip",
        0,
    ),
    ("[]ENABLED (<<Never, Flip>>[2])", "[]ENABLED Flip", 0),
    (
        "[]ENABLED (<<Never, Flip>>[x + 1])",
        "[]ENABLED (IF x = 0 THEN Never ELSE Flip)",
        12,
    ),
    (
        "[]ENABLED ([[a |-> FALSE] EXCEPT !.a = Flip].a)",
        "[]ENABLED Flip",
        0,
    ),
    (
        "[]ENABLED (LET r == [a |-> Flip] IN r.a)",
        "[]ENABLED Flip",
        0,
    ),
    (
        "[][ENABLED ([a |-> Flip].a)]_<<x, y>>",
        "[][ENABLED Flip]_<<x, y>>",
        0,
    ),
    (
        "[][ENABLED ([a |-> Never].a)]_<<x, y>>",
        "[][ENABLED Never]_<<x, y>>",
        13,
    ),
    ("Guard([a |-> Flip].a)", "[](x = 0 => ENABLED Flip)", 0),
    ("Guard([a |-> Never].a)", "[](x = 0 => ENABLED Never)", 12),
    ("K(x, y)!Always(Step)", "[][Step]_<<x, y>>", 0),
    ("K(x, y)!Always(Flip)", "[][Flip]_<<x, y>>", 13),
    ("I!Always(Step)", "[][Step]_<<x, y>>", 0),
    ("I!Always(Flip)", "[][Flip]_<<x, y>>", 13),
];

fn report(property: &str, options: &CheckOptions) -> dive_api::CheckReport {
    let source = format!("{HEAD}P == {property}\n====\n");
    let config = "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    core_final::run(&source, config, options)
}

#[test]
fn a_held_action_is_the_action_in_its_place_wherever_it_is_asked_about() {
    for (held, written, expected) in POSITIONS {
        for form in [held, written] {
            let report = report(form, &CheckOptions::dive(0));
            let json = report.to_json();
            let code = report.exit_code_for(ExitConvention::Tlc);
            assert_eq!(code, expected, "{form}: {json:#}");
            if code != 0 {
                assert_eq!(json["counterexample"]["validation"], "valid", "{form}");
            }
        }
    }
}

/// TLC evaluates the other parts of the value too. A part that has no value
/// for another reason than an unassigned variable still ends the check.
#[test]
fn a_part_beside_a_held_action_still_fails() {
    for held in [
        "[]<>ENABLED ([n |-> 1 \\div 0, a |-> Flip].a)",
        "[]ENABLED ([n |-> 1 \\div 0, a |-> Flip].a)",
        "[]ENABLED (<<Flip>>[2])",
        "[]ENABLED ([a |-> Flip].b)",
        "[]ENABLED ([[a |-> TRUE] EXCEPT !.b = Flip].b)",
        "[]<>ENABLED ([[a |-> TRUE] EXCEPT !.b = Flip].b)",
    ] {
        for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
            let report = report(held, &options);
            let json = report.to_json();
            assert!(
                matches!(report.verdict(), "evaluation-error" | "unsupported"),
                "{held}: {json:#}"
            );
        }
    }
}

/// An instance that renames a variable refuses `ENABLED` in an invariant
/// (D-081), and Core binds no operator that a property passes on.
#[test]
fn what_cannot_be_bound_is_refused_by_name() {
    for (property, why) in [
        ("I!Guard(Flip)", "ENABLED"),
        (
            "AlwaysOne(LAMBDA i : x' = i /\\ y' = y)",
            "a property that passes an operator to one of its operators (core)",
        ),
    ] {
        for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
            let report = report(property, &options);
            refused::assert_refused(&report.to_json(), report.exit_code(), why);
        }
    }
}

#[test]
fn an_action_passed_to_a_temporal_operator_is_the_action_in_its_place() {
    for base in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
        for workers in [1, 4] {
            let options = CheckOptions {
                workers,
                ..base.clone()
            };
            for (passed, written, expected) in PASSED {
                assert_eq!(exit(passed, &options), Ok(expected), "{passed}");
                assert_eq!(exit(written, &options), Ok(expected), "{written}");
            }
        }
    }
}

#[test]
fn an_action_held_in_a_value_is_decided_by_default() {
    for (held, written, expected) in HELD {
        let options = CheckOptions::dive(0);
        assert_eq!(exit(held, &options), Ok(expected), "{held}");
        assert_eq!(exit(written, &options), Ok(expected), "{written}");
        let (code, _) = exit(held, &CheckOptions::tlc(0, 0)).expect_err(held);
        assert_eq!(code, 3, "{held}");
    }
}

#[test]
fn fairness_over_variables_of_an_instance_and_of_the_action_is_refused() {
    // `<<Flip>>_<<v, w>>` primes the instance's variables and the argument's
    // (D-081). TLC stops with an error.
    for (options, why) in [
        (
            CheckOptions::dive(0),
            "over primed variables of its own and of an argument from outside that INSTANCE",
        ),
        (
            CheckOptions::tlc(0, 0),
            "(--compat=tlc: TLC reports an error here)",
        ),
    ] {
        let (code, report) = exit("I!Weak(Flip)", &options).expect_err("refused");
        refused::assert_refused(&report, code, why);
    }
}
