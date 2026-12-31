//! Step formulas under a temporal operator whose subscript has no value on
//! some step (#2761).
//!
//! TLC gives a written `<<A>>_v` its own atom, which reads `v` in both states
//! before `A`. It evaluates `[A]_v`, and an `<<A>>_v` that is an operator's
//! argument, whole: `A` comes first, and `v` is read only if `A` does not
//! decide. The expected exits are the pinned TLC's.
#![allow(clippy::expect_used, reason = "fixed test specifications")]

use dive_api::ExitConvention;
use dive_runtime::CheckOptions;

use crate::core_final;

const HEAD: &str = r"---- MODULE Case ----
EXTENDS Integers, Sequences
VARIABLES q, n
h == Head(q)
Rarely(F) == ~[]<>F
Often(F) == []<>F
Again(F) == Often(F)
Empty == q = <<>> /\ n = 0
Count == q' = q /\ n' = 1 - n
Same == q' = q /\ n' = n
Flip == q' = (IF q = <<>> THEN <<1>> ELSE <<>>) /\ n' = n
";

/// TLC's exit for an evaluation error.
const ERROR: u8 = 255;

/// The step relation, the property and TLC's exit.
const CASES: [(&str, &str, u8); 30] = [
    ("Count", "~[]<><<Len(q)' = 7>>_h", ERROR),
    ("Same", "~[]<><<Len(q)' = 7>>_h", ERROR),
    ("Flip", "~[]<><<Len(q)' = 7>>_h", ERROR),
    ("Count", "~[]<><<Len(q)' = 7>>_<<n, h>>", ERROR),
    ("Flip", "~[]<><<Len(q)' = 7>>_<<n, h>>", ERROR),
    ("Count", "~[]<><<Len(q)' < 7>>_h", ERROR),
    ("Count", "[]<><<Len(q)' = 7>>_h", ERROR),
    ("Same", "[]<><<Len(q)' = 7>>_h", ERROR),
    ("Count", "~[]<>(LET z == 1 IN <<Len(q)' = 7>>_h)", ERROR),
    ("Count", "~(\\A i \\in 1..2 : []<><<Len(q)' = 7>>_h)", ERROR),
    ("Count", "[]<>(n = 0) => ~[]<><<Len(q)' = 7>>_h", ERROR),
    (
        "Count",
        "IF n = 0 THEN ~[]<><<Len(q)' = 7>>_h ELSE n = 1",
        ERROR,
    ),
    ("Count", "Rarely(<<Len(q)' = 7>>_h)", 0),
    ("Count", "Rarely(<<Len(q)' < 7>>_h)", ERROR),
    ("Count", "Often(<<Len(q)' = 7>>_h)", 13),
    ("Same", "Again(<<Len(q)' = 7>>_h)", 13),
    ("Flip", "Often(<<Len(q)' = 7>>_<<n, h>>)", 13),
    ("Count", "Often(<<Len(q)' < 7>>_h)", ERROR),
    ("Same", "Often(<<2 \\div n = 1>>_n)", ERROR),
    ("Count", "Often([]<><<Len(q)' = 7>>_h)", ERROR),
    ("Count", "~[]<><<Head(q)' = 1>>_q", 0),
    ("Count", "[]<><<Head(q)' = 1>>_q", 13),
    ("Flip", "~[]<><<Len(q)' < 7>>_q", 13),
    ("Count", "<>[][Len(q)' < 7]_h", 0),
    ("Count", "~<>[][Len(q)' < 7]_h", 13),
    ("Flip", "~<>[][Len(q)' < 7]_h", 13),
    ("Same", "~<>[][Len(q)' < 7]_h", 13),
    ("Count", "<>[][Len(q)' = 7]_h", ERROR),
    ("Same", "<>[][Len(q)' = 7]_h", ERROR),
    ("Count", "~<>[][Len(q)' = 7]_h", ERROR),
];

#[test]
fn a_subscript_is_read_where_tlc_reads_it() {
    for (next, property, expected) in CASES {
        let source = format!(
            "{HEAD}Spec == Empty /\\ [][{next}]_<<q, n>> /\\ WF_<<q, n>>({next})\nP == {property}\n====\n"
        );
        let config = "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
        for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
            let report = core_final::run(&source, config, &options);
            let json = report.to_json();
            let code = report.exit_code_for(ExitConvention::Tlc);
            let case = format!("{next} with {property}: {json:#}");
            // Core may refuse an error that it does not place as TLC does.
            if expected == ERROR && report.verdict() == "unsupported" {
                assert_eq!(code, 3, "{case}");
                continue;
            }
            assert_eq!(code, expected, "{case}");
            if code == 13 {
                assert_eq!(json["counterexample"]["validation"], "valid", "{case}");
            }
        }
    }
}

/// The properties, and whether the default profile answers under the `VIEW`
/// that drops `c`. TLC stops on all but the last two without the `VIEW`.
const VIEWS: [(&str, &str); 4] = [
    (
        "~[]<><<x' = 7>>_(IF c = 0 THEN x ELSE Head(q))",
        "evaluation-error",
    ),
    (
        "~[]<><<x' = 7>>_<<x, IF c = 0 THEN x ELSE Head(q)>>",
        "evaluation-error",
    ),
    ("~[]<><<x' = 7>>_<<x, c>>", "success"),
    ("~[]<><<x' = 7>>_(IF c = 0 THEN x ELSE 9)", "success"),
];

#[test]
fn a_subscript_without_a_value_is_not_hidden_by_a_view() {
    for (property, expected) in VIEWS {
        let source = format!(
            "---- MODULE Case ----\nEXTENDS Integers, Sequences\nVARIABLES q, x, c\n\
             Init == q = <<>> /\\ x = 0 /\\ c \\in 0..1\n\
             Next == x' = (x + 1) % 3 /\\ q' = q /\\ c' = c\n\
             Spec == Init /\\ [][Next]_<<q, x, c>> /\\ WF_<<q, x, c>>(Next)\n\
             Kept == <<q, x>>\nP == {property}\n====\n"
        );
        let config = "SPECIFICATION Spec\nPROPERTY P\nVIEW Kept\n";
        let report = core_final::run(&source, config, &CheckOptions::dive(0));
        assert_eq!(
            report.verdict(),
            expected,
            "{property}: {:#}",
            report.to_json()
        );
        if expected == "evaluation-error" {
            assert_eq!(
                report.to_json()["counterexample"]["validation"],
                "valid",
                "{property}"
            );
        }
    }
}

/// The error of the subscript is reported from the graph without the `VIEW`,
/// with a trace.
#[test]
fn an_error_behind_a_view_is_reported_without_the_view() {
    let source = "---- MODULE Case ----\nEXTENDS Integers\nVARIABLES x, c\n\
         Init == x = 0 /\\ c \\in 0..1\nNext == x' = 1 - x /\\ c' = c\n\
         View == x\nSpec == Init /\\ [][Next]_<<x, c>>\n\
         P == ~[]<><<x' = 7>>_(1 \\div (1 - c))\n====\n";
    let config = "SPECIFICATION Spec\nPROPERTY P\nVIEW View\n";
    let report = core_final::run(source, config, &CheckOptions::dive(0));
    let document = report.to_json();
    let message = document["message"].as_str().unwrap_or_default();
    assert_eq!(report.verdict(), "evaluation-error", "{document:#}");
    assert_eq!(document["error_site"], "temporal-step", "{document:#}");
    assert_eq!(
        document["counterexample"]["validation"], "valid",
        "{document:#}"
    );
    assert!(message.contains("The second argument of"), "{message}");
}
