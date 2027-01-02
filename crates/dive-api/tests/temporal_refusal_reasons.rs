//! A temporal check that Core refuses names what it refuses and where (#2541).
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use crate::core_final;
use crate::refused;

use dive_runtime::CheckOptions;

const GENERIC: &str = "report is not implemented";

/// Checks that both profiles refuse `body` for each of `names`, at line
/// `line` of the module, whose body starts on line 6.
fn refuses(name: &str, body: &str, cfg: &str, names: &[&str], line: Option<usize>) {
    refuses_at(name, body, cfg, [(names, line); 2]);
}

/// [`refuses`] with the names and the line for the default profile, and those
/// for the TLC profile.
fn refuses_at(name: &str, body: &str, cfg: &str, refusals: [(&[&str], Option<usize>); 2]) {
    let source = format!(
        "---- MODULE Case ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 1\n\
         Next == x' \\in 0..2\n{body}\nLive == <>(x = 0)\n====\n"
    );
    let cfg = format!("SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n{cfg}");
    for (options, (names, line)) in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)]
        .into_iter()
        .zip(refusals)
    {
        let report = core_final::run(&source, &cfg, &options);
        let json = report.to_json();
        for feature in names {
            refused::assert_refused(&json, report.exit_code(), feature);
        }
        let message = json["message"].as_str().unwrap_or_default();
        assert!(!message.contains(GENERIC), "{name}: {message}");
        if let Some(line) = line {
            assert!(
                message.contains(&format!("(at line {line}, col ")),
                "{name}: {message}"
            );
        }
        assert!(message.contains("of module Case"), "{name}: {message}");
    }
}

/// A fair recursive action whose last call does `end`.
fn recursive(end: &str) -> String {
    format!(
        "RECURSIVE A(_)\nA(k) == IF k = 0\n  THEN {end}\n  ELSE A(k - 1)\n\
         Spec == Init /\\ [][Next]_x /\\ WF_x(A(x))"
    )
}

#[test]
fn print_is_named() {
    let body = recursive("PrintT(k) /\\ x' = 0");
    refuses("recursive", &body, "", &["TLC!PrintT"], Some(8));
    let body = "Spec == Init /\\ [][Next]_x /\\ WF_x(PrintT(x) /\\ x' = 0)";
    refuses("direct", body, "", &["TLC!PrintT"], None);
}

#[test]
fn a_configured_definition_that_prints_is_named() {
    let body = format!(
        "Loud == PrintT(1) /\\ x' = 0\nD == x' = 0\n{}",
        recursive("D")
    );
    refuses(
        "configured",
        &body,
        "CONSTANT D <- Loud\n",
        &["TLC!PrintT"],
        Some(6),
    );
}

#[test]
fn registers_are_named() {
    let set = recursive("TLCSet(1, k) /\\ x' = 0");
    refuses("set", &set, "", &["TLC!TLCSet"], Some(8));
    let get = recursive("TLCGet(\"level\") > 0 /\\ x' = 0");
    refuses("get", &get, "", &["TLC!TLCGet"], Some(8));
}

#[test]
fn recursion_in_a_let_is_named() {
    let body = "A(n) == LET RECURSIVE B(_)\n            B(k) == IF k = 0 THEN ENABLED (x' = 5) /\\ x' = 0 ELSE B(k - 1)\n\
                \x20       IN B(n)\nSpec == Init /\\ [][Next]_x /\\ WF_x(A(x))";
    refuses(
        "let",
        body,
        "",
        &["the recursive operator `B` defined in a LET"],
        Some(8),
    );
}

#[test]
fn recursion_from_an_instance_is_named() {
    let body = "---- MODULE Inner ----\nEXTENDS Integers\nVARIABLE v\nRECURSIVE A(_)\n\
                A(k) == IF k = 0 THEN ENABLED (v' = 5) /\\ v' = 0 ELSE A(k - 1)\n====\nI == INSTANCE Inner WITH v <- x\n\
                Spec == Init /\\ [][Next]_x /\\ WF_x(I!A(x))";
    // The TLC profile does not read an `ENABLED` in an instance.
    refuses_at(
        "instance",
        body,
        "",
        [
            (&["the recursive operator `A` from an INSTANCE"], Some(10)),
            (&["ENABLED outside the Boolean spine"], Some(12)),
        ],
    );
}

#[test]
fn action_composition_is_named() {
    let body = recursive("(x' = 0) \\cdot (x' = x)");
    refuses(
        "compose",
        &body,
        "",
        &["action composition (`\\cdot`)"],
        Some(8),
    );
}

#[test]
fn a_recursive_action_passed_as_an_operator_is_named() {
    let body = "Do(F(_), v) == F(v)\nRECURSIVE A(_)\nA(k) == IF k = 0 THEN ENABLED (x' = 5) /\\ x' = 0 ELSE A(k - 1)\n\
                Spec == Init /\\ [][Next]_x /\\ WF_x(Do(A, x))";
    refuses(
        "argument",
        body,
        "",
        &["the recursive operator `A` passed as an operator argument"],
        Some(9),
    );
}

#[test]
fn an_operand_without_a_boolean_value_is_named() {
    let source = "---- MODULE Case ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 1\n\
                  Next == x' \\in 0..2\nSpec == Init /\\ [][Next]_x /\\ []<>1\n\
                  Live == <>(x = 0)\n====\n";
    let cfg = "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    // The default profile reports TLC's error, which comes before Init.
    for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
        let report = core_final::run(source, cfg, &options);
        let json = report.to_json();
        if options.profile == dive_eval::Profile::Tlc {
            refused::assert_refused(&json, report.exit_code(), "Expected TRUE or FALSE");
        } else {
            assert_eq!(json["verdict"], "evaluation-error", "{json}");
            assert_eq!(json["tlc"]["exit_status"], 255, "{json}");
            assert!(json["counterexample"].is_null(), "{json}");
        }
        let message = json["message"].as_str().unwrap_or_default();
        assert!(message.contains("Expected TRUE or FALSE"), "{message}");
        assert!(message.contains("of module Case"), "{message}");
    }
}
