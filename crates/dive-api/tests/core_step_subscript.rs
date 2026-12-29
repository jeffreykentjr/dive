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
