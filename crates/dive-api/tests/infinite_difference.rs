//! The difference of an infinite set inside larger sets (#2642): membership,
//! subset and finiteness answer exactly; enumerating or comparing one refuses.
//! `conformance/corpus/infinite-set-difference` holds the forms TLC answers.
#![allow(clippy::expect_used, reason = "test assertions")]

use crate::core_final;

use dive_api::ExitConvention;
use dive_runtime::CheckOptions;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// `inv` over `x`, which goes from 3 to 1, checked in both profiles.
fn check(init: &str, inv: &str, exit: u8, reason: &str) {
    let source = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE x\n\
         Ts == Nat \\ {{0}}\nInit == {init}\nNext == x \\in Int /\\ x > 1 /\\ x' = x - 1\n\
         Inv == {inv}\n====\n"
    );
    for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
        let report = core_final::run(&source, CFG, &options);
        let json = report.to_json();
        let at = format!("{init} {inv}: {json}");
        assert_eq!(report.exit_code_for(ExitConvention::Tlc), exit, "{at}");
        if exit == 3 {
            let message = json["message"].as_str().unwrap_or_default();
            assert!(message.contains(reason), "{at}");
        }
        if exit == 12 {
            assert_eq!(json["counterexample"]["validation"], "valid", "{at}");
        }
    }
}

#[test]
fn sets_built_on_an_infinite_difference_are_not_enumerated() {
    let refused = "enumerating a set built on the difference of an infinite set";
    for inv in [
        "\\E y \\in Ts : y = x",
        "\\A y \\in Ts : y > 0",
        "{y \\in Ts : y < x} = {}",
        "(CHOOSE y \\in Ts : y >= x) > 0",
        "\\A s \\in SUBSET Ts : x \\in s \\/ x \\notin s",
        "Cardinality(Ts) > x",
        "Cardinality([a : Ts]) > x",
        "Ts \\subseteq Nat",
    ] {
        check("x = 3", inv, 3, refused);
    }
    check("x \\in Ts", "x > 0", 3, refused);
}

#[test]
fn sets_built_on_an_infinite_difference_are_not_compared() {
    let refused = "mathematical identity of a symbolic";
    for inv in [
        "Ts # Nat",
        "Ts # {x}",
        "Ts = Nat \\ {0}",
        "[a : Ts] # [a : 1..x]",
        "{Ts} # {1..x}",
    ] {
        check("x = 3", inv, 3, refused);
    }
    check("x = Ts", "TRUE", 3, refused);
}

#[test]
fn finiteness_is_exact_or_refused() {
    for inv in [
        "~IsFiniteSet(Nat \\ {x})",
        "~IsFiniteSet([a : Nat \\ {x}])",
        "~IsFiniteSet(SUBSET (Nat \\ {x}))",
        "~IsFiniteSet((Nat \\ {x}) \\ {0})",
        "IsFiniteSet((Nat \\ {x}) \\X {})",
        "IsFiniteSet((0..x) \\ Ts)",
    ] {
        check("x = 3", inv, 0, "");
        let not = format!("x = 2 => ~({inv})");
        check("x = 3", &not, 12, "");
    }
    // `Nat \ (Nat \ {x})` is `{x}`.
    check("x = 3", "IsFiniteSet(Nat \\ (Nat \\ {x}))", 3, "");
}

#[test]
fn an_infinite_right_side_answers_membership() {
    for (inv, exit) in [
        ("[a |-> -x] \\in [a : Int \\ Nat]", 0),
        ("[a |-> x] \\in [a : Int \\ Nat]", 12),
        ("[a |-> x] \\in [a : Nat \\ (Nat \\ {1, 2, 3})]", 0),
        ("[a |-> x] \\in [a : Nat \\ (Nat \\ {2, 3})]", 12),
        (
            "<<>> \\in Seq(Nat \\ Int) /\\ <<x>> \\notin Seq(Nat \\ Int)",
            0,
        ),
        ("<<x>> \\in Seq(Nat \\ Int)", 12),
    ] {
        check("x = 3", inv, exit, "");
    }
}

/// `Nat \ (Nat \ {1})` is `{1}` and `Nat \ Int` is empty: how a domain is
/// written does not tell it from another. A formula that is TRUE never ends in
/// a violation and one that is FALSE never in success, whichever way it is
/// asked; the default profile answers those with a definite exit below.
#[test]
fn a_function_domain_is_not_compared_as_written() {
    let one = "Nat \\ (Nat \\ {1})";
    let decided = |formula: String, holds: bool| (formula, holds, true);
    let open = |formula: String, holds: bool| (formula, holds, false);
    for (formula, holds, answered) in [
        open(
            format!("<<5>> \\notin ([{one} -> Nat] \\ {{<<6>>}})"),
            false,
        ),
        decided(
            "<<>> \\notin ([Nat \\ Nat -> Nat] \\ {<<6>>})".into(),
            false,
        ),
        open(
            "<<>> \\notin ([Nat \\ Int -> {1}] \\ [Nat -> Nat])".into(),
            false,
        ),
        open(
            "~(<<5, 6>> \\in ([(Nat \\ (Nat \\ {1, 2})) -> Nat] \\ {}))".into(),
            false,
        ),
        open(
            format!("<<5>> \\notin ([{one} -> Nat] \\cup [{{2}} -> Nat])"),
            false,
        ),
        open(
            format!("<<5>> \\in [{{1}} -> Nat] \\ [{one} -> Nat]"),
            false,
        ),
        // The function has an argument that the domain lacks, or the domain
        // is infinite.
        decided(
            format!("<<5, 6>> \\notin ([{one} -> Nat] \\ {{<<6>>}})"),
            true,
        ),
        decided("<<5>> \\notin ([Ts -> Nat] \\ {<<6>>})".into(), true),
        decided("<<>> \\notin [Ts -> {y \\in Nat : y > 0}]".into(), true),
        // The domain of the function is the difference.
        open(
            "[n \\in Ts |-> 1] \\notin [Nat \\ {0, 0 - 1} -> Nat]".into(),
            false,
        ),
        // A union that holds a difference.
        decided(
            "<<5, 6>> \\notin ([(Nat \\ Nat) \\cup (Nat \\ {2}) -> Nat] \\ {<<6>>})".into(),
            true,
        ),
        // Sets, tuples and keys that hold a difference.
        open(format!("{{1}} \\notin {{{one}, {{2}}}}"), false),
        open(format!("<<{one}>> # <<{{1}}>>"), false),
        open(format!("<<{one}>> \\notin {{<<{{1}}>>, <<{{2}}>>}}"), false),
        open(
            format!("[r |-> {one}] \\notin [r : {{{{1}}, {{2}}}}]"),
            false,
        ),
        open(format!("Cardinality({{{one}, {{1}}}}) = 2"), false),
        open(format!("({{{{1}}}} \\cup {{{one}}}) # {{{{1}}}}"), false),
        open(format!("({{{{1}}}} \\cap {{{one}}}) = {{}}"), false),
        open(format!("({{{{1}}}} \\ {{{one}}}) # {{}}"), false),
        open(
            format!("[[s \\in {{{{1}}, {{2}}}} |-> 0] EXCEPT ![{one}] = 7][{{1}}] = 0"),
            false,
        ),
        open(format!("[s \\in {{{{1}}, {{2}}}} |-> 0][{one}] # 0"), false),
        open(
            format!("(CASE {{1}} = {one} -> TRUE [] OTHER -> FALSE) = FALSE"),
            false,
        ),
    ] {
        for (asked, truth) in [(formula.clone(), holds), (format!("~({formula})"), !holds)] {
            // Once as a constant, once with a state-dependent operand.
            for inv in [asked.clone(), format!("({asked}) /\\ x > 0")] {
                let source = format!(
                    "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE x\n\
                     Ts == Nat \\ {{0}}\nInit == x = 3\nNext == x > 1 /\\ x' = x - 1\n\
                     Inv == {inv}\n====\n"
                );
                for (options, tlc) in [
                    (CheckOptions::dive(0), false),
                    (CheckOptions::tlc(0, 0), true),
                ] {
                    let report = core_final::run(&source, CFG, &options);
                    let exit = report.exit_code_for(ExitConvention::Tlc);
                    let at = format!("tlc={tlc} {inv}: {}", report.to_json());
                    // A constant invariant that is FALSE has a code of its own.
                    let right = match (truth, inv == asked) {
                        (true, _) => 0,
                        (false, true) => 151,
                        (false, false) => 12,
                    };
                    if answered && !tlc {
                        assert_eq!(exit, right, "{at}");
                    } else {
                        assert!(exit == right || exit == 3 || tlc && exit == 75, "{at}");
                    }
                }
            }
        }
    }
}

/// An intersection with an infinite set on either side is listed from the
/// finite one, by the search and by the check of its counterexample (#2821).
#[test]
fn an_intersection_is_listed_from_its_finite_side() {
    let pairs = "((1..2) \\X (1..2))";
    for infinite in [
        "[1..2 -> Nat]",
        "(Nat \\X Nat)",
        "([1..2 -> Nat] \\cup {<<0, 0>>})",
        "([1..2 -> Nat] \\ {<<0, 0>>})",
    ] {
        for both in [
            format!("({infinite} \\cap {pairs})"),
            format!("({pairs} \\cap {infinite})"),
        ] {
            for listed in [
                format!("{{e : e \\in {both}}} = {pairs}"),
                format!("UNION {{{{e}} : e \\in {both}}} = {pairs}"),
                format!("Cardinality({{e : e \\in {both}}}) = 4"),
            ] {
                for (inv, exit) in [
                    (format!("x > 0 => {listed}"), 0),
                    (format!("x > 0 => ~({listed})"), 12),
                ] {
                    let source = format!(
                        "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
                         Init == x = 3\nNext == x > 1 /\\ x' = x - 1\nInv == {inv}\n====\n"
                    );
                    let report = core_final::run(&source, CFG, &CheckOptions::dive(0));
                    let json = report.to_json();
                    assert_eq!(
                        report.exit_code_for(ExitConvention::Tlc),
                        exit,
                        "{inv}: {json}"
                    );
                    if exit == 12 {
                        assert_eq!(json["counterexample"]["validation"], "valid", "{inv}");
                    }
                }
            }
        }
    }
}
