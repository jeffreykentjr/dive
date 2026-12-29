//! Sets that hold a typed model value beside a value outside its type
//! (#2806, D-062).
//!
//! TLA+ does not say whether `A_1` is 1, so the size of `{A_1, 1}` is open,
//! like that of `{TRUE, 1}`. The validator's evaluator checks the same
//! expressions in `dive-eval`'s `eq3_cases` test.
#![allow(clippy::expect_used, reason = "fixed test specifications")]

use dive_api::ExitConvention;
use dive_runtime::CheckOptions;

use crate::core_final;

const CONFIG: &str =
    "CONSTANTS a = A_1 c = A_2 b = B_1 m = free\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

/// The exit under TLC's convention and the message of a check of `claim`.
fn check(claim: &str) -> (u8, String) {
    let source = format!(
        "---- MODULE Case ----\nEXTENDS Integers, FiniteSets\nCONSTANTS a, b, c, m\nVARIABLE x\n\
         Init == x = 0\nNext == x' = 1 - x\nInv == x \\in 0..1 /\\ {claim}\n====\n"
    );
    let report = core_final::run(&source, CONFIG, &CheckOptions::dive(0));
    let message = report.to_json()["message"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    (report.exit_code_for(ExitConvention::Tlc), message)
}

/// Every kind of value outside the type of `a`, as in TLC.
const OUTSIDE: [&str; 6] = ["1", "\"A_1\"", "TRUE", "{1}", "<<1>>", "b"];

#[test]
fn a_size_that_depends_on_a_typed_model_value_stops() {
    for other in OUTSIDE {
        for claim in [
            "Cardinality({a, Q}) = 2",
            "Cardinality({Q, a}) = 2",
            "Cardinality({a, Q}) = 1",
            "Cardinality({a} \\cup {Q}) = 2",
            "Cardinality(UNION {{a}, {Q}}) = 2",
            "Cardinality({k \\in {a, Q} : TRUE}) = 2",
            "Cardinality({<<k>> : k \\in {a, Q}}) = 2",
            "{a, Q} = {a}",
            "{a, Q} # {a}",
            "UNION {{a}, {Q}} = {a}",
            "a = Q",
        ] {
            let claim = claim.replace('Q', other);
            let (exit, message) = check(&claim);
            assert_eq!(exit, 75, "{claim}: {message}");
        }
        let (_, message) = check(&format!("Cardinality({{a, {other}}}) = 2"));
        assert!(
            message.contains("unspecified-value: "),
            "{other}: {message}"
        );
    }
}

#[test]
fn a_claim_that_holds_in_every_reading_is_answered() {
    for other in OUTSIDE {
        for (claim, exit) in [
            ("a \\in {Q, a}", 0),
            ("Q \\in {a, Q}", 0),
            ("Cardinality({a, Q}) \\in {1, 2}", 0),
            ("Cardinality({a, Q}) > 2", 12),
            ("Cardinality({<<a>>, <<Q>>}) \\in {1, 2}", 0),
            ("Cardinality({<<a, 2>>, <<Q, 3>>}) = 1", 12),
            ("{<<k>> : k \\in {c, m, Q}} = {\"s\"}", 12),
            ("{b, {TRUE, b}} = {Q}", 12),
            ("[k \\in {a, Q} |-> 0][Q] = 0", 0),
            ("\\A k \\in {a, Q} : k \\in {a, Q}", 0),
            ("(x = 0 /\\ Cardinality({a, Q}) \\in {1, 2})", 12),
        ] {
            let claim = claim.replace('Q', other);
            let (got, message) = check(&claim);
            assert_eq!(got, exit, "{claim}: {message}");
        }
    }
}

#[test]
fn values_of_one_type_and_untyped_values_stay_distinct() {
    for claim in [
        "Cardinality({a, c}) = 2",
        "{a, c} # {a}",
        "Cardinality({a, m, c}) = 3",
        "Cardinality({m, 1}) = 2",
        "Cardinality({m, b}) = 2",
    ] {
        let (exit, message) = check(claim);
        assert_eq!(exit, 0, "{claim}: {message}");
    }
}
