//! A step property `[][A]_v` that an operator of a nested instance gives
//! (#2762).
//!
//! TLC opens an operator with arguments only outside an instance. Inside one
//! it takes the property for a temporal formula and stops at its action (2214,
//! exit 255, D-048). The default profile answers it, with the class and exit
//! code the property has when it is written out.
#![allow(clippy::expect_used, reason = "fixed test specifications")]

use dive_api::ExitConvention;
use dive_runtime::CheckOptions;

use crate::core_final;

const HEAD: &str = r"---- MODULE Case ----
EXTENDS Integers
---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
Step(p) == [][v' < p]_v
Both(p) == [](w < 2) /\ [][v' < p]_v
Below(p) == [](v < p)
====
---- MODULE Mid ----
EXTENDS Integers
VARIABLES v, w
A == INSTANCE G
Step(p) == A!Step(p)
StepTwo == A!Step(2)
Both(p) == A!Both(p)
Below(p) == A!Below(p)
====
---- MODULE Swap ----
EXTENDS Integers
VARIABLES v, w
A(q) == INSTANCE G WITH v <- w + q, w <- 1 - v
Step(p) == A(1)!Step(p)
====
---- MODULE Top ----
EXTENDS Integers
VARIABLES v, w
B == INSTANCE Mid
Step(p) == B!Step(p)
====
VARIABLES x, y
D == INSTANCE G WITH v <- x, w <- 1 - y
I == INSTANCE Mid WITH v <- x, w <- 1 - y
S == INSTANCE Swap WITH v <- 1 - y, w <- x
T == INSTANCE Top WITH v <- x, w <- 1 - y
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ y' = 1 - y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
";

const STEP: (&str, u8) = ("action-property-violation", 13);

/// The property, the default profile's verdict and exit (in TLC's codes), and
/// TLC's exit.
const CASES: [(&str, (&str, u8), u8); 13] = [
    ("D!Step(2)", STEP, 13),
    ("I!Step(2)", STEP, 255),
    ("I!StepTwo", STEP, 255),
    ("T!Step(2)", STEP, 255),
    ("\\A i \\in 2..2 : I!Step(i)", STEP, 255),
    ("S!Step(3)", STEP, 255),
    ("S!Step(4)", ("success", 0), 255),
    ("D!Both(2)", STEP, 13),
    ("I!Both(2)", STEP, 255),
    ("D!Step(3)", ("success", 0), 0),
    ("I!Step(3)", ("success", 0), 255),
    ("T!Step(3)", ("success", 0), 255),
    // TLC checks this one as a temporal formula, and so does Core.
    ("I!Below(2)", ("liveness-violation", 13), 13),
];

#[test]
fn a_nested_step_property_has_the_class_it_has_when_written_out() {
    for (property, (verdict, exit), tlc) in CASES {
        let source = format!("{HEAD}P == {property}\n====\n");
        let config = "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
        let report = core_final::run(&source, config, &CheckOptions::dive(0));
        let json = report.to_json();
        assert_eq!(report.verdict(), verdict, "{property}: {json:#}");
        assert_eq!(
            report.exit_code_for(ExitConvention::Tlc),
            exit,
            "{property}: {json:#}"
        );
        if exit != 0 {
            assert_eq!(json["counterexample"]["validation"], "valid", "{property}");
        }
        let report = core_final::run(&source, config, &CheckOptions::tlc(0, 0));
        assert_eq!(
            report.exit_code_for(ExitConvention::Tlc),
            tlc,
            "{property}: {:#}",
            report.to_json()
        );
    }
}
