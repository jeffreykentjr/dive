//! Calls that are evaluated whole: operators of the standard modules that take
//! an operator, such as `FoldSet`, and recursive operators defined in a `LET`.
//! They stand in temporal properties and fair actions (#2949, #2973) and under
//! a prime (#2948).
//!
//! Every value and exit code was run on pinned TLC tlc-2026.10.06.014338, jar
//! SHA-256 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d,
//! one worker, with the pinned community modules.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::sync::atomic::{AtomicU32, Ordering};

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};

const MODULE: &str = r#"---- MODULE M ----
EXTENDS Integers, FiniteSets, Sequences, FiniteSetsExt, SequencesExt, Functions, Bags, BagsExt, Folds, TLC
VARIABLE x
RECURSIVE Down(_), Rec(_, _), Hidden(_), Top(_)
Down(n) == IF n <= 0 THEN <<>> ELSE <<n>> \o Down(n - 1)
Rec(op(_, _), n) == IF n = 0 THEN x ELSE op(n, Rec(op, n - 1))
Hidden(v) == IF v = 0 THEN IF PrintT("hidden") THEN 1 ELSE 2 ELSE Hidden(v - 1)
Plus(a, b) == a + b
Total == SumSet({x, 5})
Q == <<x, 5, 2>>
F == [i \in 1..3 |-> i + x]
Ap(op(_), v) == op(v)
Tot[n \in 0..4] == IF n = 0 THEN x ELSE n + Tot[n - 1]
Con[n \in 0..4] == IF n = 0 THEN 1 ELSE n * Con[n - 1]
Fac(n) == LET RECURSIVE Fact(_) Fact(k) == IF k = 0 THEN 1 ELSE k * Fact(k - 1) IN Fact(n)
FacX(n) == LET RECURSIVE Fact(_) Fact(k) == IF k = 0 THEN x ELSE k * Fact(k - 1) IN Fact(n)
FacC(a, n) == LET RECURSIVE G(_) G(k) == IF k = 0 THEN a ELSE k + G(k - 1) IN G(n)
SumR(S) ==
  LET RECURSIVE G(_)
      G(T) == IF T = {} THEN 0 ELSE LET y == CHOOSE y \in T : TRUE IN y + G(T \ {y})
  IN G(S)
Sum2(op(_), S) ==
  LET RECURSIVE G(_)
      G(T) == IF T = {} THEN 0 ELSE LET y == CHOOSE y \in T : TRUE IN op(y) + G(T \ {y})
  IN G(S)
FoldC(a, S) == FoldSet(LAMBDA u, v : u + v + a, 0, S)
FoldP(a, S) == FoldSet(LAMBDA u, v : u + v + a', 0, S)
Top(n) == IF n = 0 THEN SumSet({x, 1}) ELSE Fac(n) + Top(n - 1)
I1 == INSTANCE Inner WITH K <- x, Op <- Fac
I2 == INSTANCE Inner WITH K <- 2, Op <- LAMBDA a : a + x
I3(a) == INSTANCE Inner WITH K <- a, Op <- LAMBDA b : b + x
"#;

const INNER: &str = r"---- MODULE Inner ----
EXTENDS Integers, FiniteSetsExt
CONSTANT K, Op(_)
RECURSIVE Up(_)
Sum(n) == SumSet({K, n})
Rc(n) == LET RECURSIVE G(_) G(k) == IF k = 0 THEN K ELSE Op(k) + G(k - 1) IN G(n)
Ho == FoldSet(LAMBDA a, b : Op(a) + b + K, 0, {1, 3})
Up(n) == IF n = 0 THEN K ELSE Op(n) + Up(n - 1)
====
";

const STEP: &str = r"---- MODULE Step ----
EXTENDS Integers
VARIABLE v
RECURSIVE A(_, _)
A(k, m) == IF k = 0 THEN v < m /\ v' = v + 1 ELSE A(k - 1, m)
====
";

/// A place for a claim, and the exit code and distinct states of TLC for a
/// true claim and for its negation.
struct Place<'a> {
    text: &'a str,
    check: &'a str,
    ends: [(i32, u64); 2],
}

/// Inside a temporal formula that a property passes on.
const PASSED: Place<'static> = Place {
    text: "Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nT(p) == p /\\ <>(x = 2)\nPr == T(<>(x = 1 /\\ (@)))",
    check: "SPECIFICATION Spec\nPROPERTY Pr",
    ends: [(0, 3), (13, 3)],
};

/// The claim is about the state `x = 1`.
const PLACES: &[Place<'static>] = &[
    // In a property.
    Place {
        text: "Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == <>(x = 1 /\\ (@))",
        check: "SPECIFICATION Spec\nPROPERTY Pr",
        ends: [(0, 3), (13, 3)],
    },
    // As the argument of a property.
    Place {
        text: "Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nT(p) == <>(x = 1 /\\ p)\nPr == T(@)",
        check: "SPECIFICATION Spec\nPROPERTY Pr",
        ends: [(0, 3), (13, 3)],
    },
    // In the next-state relation, which is fair.
    Place {
        text: "Next == x < 2 /\\ (x = 1 => (@)) /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == <>(x = 2)",
        check: "SPECIFICATION Spec\nPROPERTY Pr",
        ends: [(0, 3), (13, 2)],
    },
    // Under a prime in a fair action.
    Place {
        text: "Next == x < 2 /\\ x' = x + 1\nA == Next /\\ (x = 0 => (@)')\nSpec == Init /\\ [][Next]_x /\\ WF_x(A)\nPr == <>(x = 1)",
        check: "SPECIFICATION Spec\nPROPERTY Pr",
        ends: [(0, 3), (13, 3)],
    },
    // Inside ENABLED in a property.
    Place {
        text: "Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == <>(x = 0 /\\ ENABLED (Next /\\ (@)'))",
        check: "SPECIFICATION Spec\nPROPERTY Pr",
        ends: [(0, 3), (13, 3)],
    },
    // Under a prime in the next-state relation.
    Place {
        text: "Next == x < 2 /\\ x' = x + 1 /\\ (x = 0 => (@)')",
        check: "INIT Init\nNEXT Next",
        ends: [(0, 3), (0, 1)],
    },
    // Through a definition under a prime.
    Place {
        text: "D == (@)\nNext == x < 2 /\\ x' = x + 1 /\\ (x = 0 => D')",
        check: "INIT Init\nNEXT Next",
        ends: [(0, 3), (0, 1)],
    },
    // Under a prime in an action property.
    Place {
        text: "Next == x < 2 /\\ x' = x + 1\nPr == [][x = 0 => (@)']_x",
        check: "INIT Init\nNEXT Next\nPROPERTY Pr",
        ends: [(0, 3), (13, 2)],
    },
];

struct Run {
    exit: i32,
    distinct: Option<u64>,
    validation: String,
    message: String,
}

fn run(text: &str, check: &str, compat_tlc: bool) -> Run {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-whole-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(&file, format!("{MODULE}Init == x = 0\n{text}\n====\n")).expect("module");
    std::fs::write(dir.join("Inner.tla"), INNER).expect("instance");
    std::fs::write(dir.join("Step.tla"), STEP).expect("second instance");
    let config = dir.join("M.cfg");
    std::fs::write(&config, format!("{check}\nCHECK_DEADLOCK FALSE\n")).expect("cfg");
    let request = CheckRequest {
        config: Some(config),
        file,
        workers: Some(1),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    let doc = report.to_json();
    Run {
        exit: report.exit_code_for(ExitConvention::Tlc).into(),
        distinct: doc["statistics"]["distinct"].as_u64(),
        validation: doc["counterexample"]["validation"]
            .as_str()
            .unwrap_or_default()
            .to_owned(),
        message: doc["message"].as_str().unwrap_or_default().to_owned(),
    }
}

/// `claim` and its negation end in `place` as on TLC.
fn holds(place: &Place<'_>, claim: &str, profiles: &[bool]) {
    for &compat in profiles {
        for (claim, (exit, distinct)) in [
            (claim.to_owned(), place.ends[0]),
            (format!("~({claim})"), place.ends[1]),
        ] {
            let text = place.text.replace('@', &claim);
            let got = run(&text, place.check, compat);
            let at = format!("{text}\ncompat {compat}: {}", got.message);
            assert_eq!((got.exit, got.distinct), (exit, Some(distinct)), "{at}");
            if exit != 0 {
                assert_eq!(got.validation, "valid", "{at}");
            }
        }
    }
}

fn hold(claims: &[&str]) {
    for claim in claims {
        for place in PLACES {
            holds(place, claim, &[false, true]);
        }
    }
}

#[test]
fn folds_over_sets_are_evaluated() {
    hold(&[
        "Total = 6",
        "FoldSet(LAMBDA a, b : a + b + x, 0, {1, 5}) = 8",
        "FoldSet(Plus, x, {1, 5}) = 7",
        "ReduceSet(LAMBDA a, b : a + b + x, {1, 5}, 0) = 8",
        "ProductSet({x, 5}) = 5",
        "Quantify({1, 5}, LAMBDA a : a > x) = 1",
        "\\E i \\in {1, 2} : SumSet({i, x}) = 3",
        "[i \\in {1, 2} |-> FoldSet(LAMBDA a, b : a + b + i, x, {1, 5})] = <<9, 11>>",
    ]);
}

#[test]
fn folds_over_functions_and_sequences_are_evaluated() {
    hold(&[
        "FoldFunction(LAMBDA a, b : a + b + x, 0, F) = 12",
        "SumFunction(F) = 9",
        "SumFunction(Tot) = 25",
        "FoldSeq(LAMBDA a, b : a + b * x, 0, Q) = 8",
        "FoldLeft(LAMBDA a, b : a - b * x, 0, Q) = -8",
        "FoldRight(LAMBDA a, b : a - b * x, Q, 0) = -2",
        "FoldLeftDomain(LAMBDA a, i : a + Q[i] * i, 0, Q) = 17",
        "FoldRightDomain(LAMBDA i, a : a + Q[i] * i, Q, 0) = 17",
    ]);
}

#[test]
fn searches_and_sorts_are_evaluated() {
    hold(&[
        "SelectInSeq(Q, LAMBDA a : a > x) = 2",
        "SelectLastInSeq(Q, LAMBDA a : a > x) = 3",
        "SelectSeq(Q, LAMBDA a : a > x) = <<5, 2>>",
        "SelectSeq(Q, LAMBDA a : Len(Down(a)) > x) = <<5, 2>>",
        "SelectSeq(Q, LAMBDA a : Fac(x) < a) = <<5, 2>>",
        "SetToSortSeq({x, 5, 3}, LAMBDA a, b : a > b) = <<5, 3, 1>>",
        "RemoveFirstMatch(Q, LAMBDA a : a > x) = <<1, 2>>",
        "BagOfAll(LAMBDA a : a + x, SetToBag({1, 5})) = (2 :> 1 @@ 6 :> 1)",
    ]);
}

#[test]
fn recursive_let_operators_are_evaluated() {
    hold(&[
        "Fac(x) + Fac(3) = 7",
        "FacX(2) = 2",
        "FacC(x, 2) = 4",
        "FacC(Total, 2) = 9",
        "SumR({x, 5}) = 6",
        "\\A i \\in 0..2 : Fac(i) + x > 1",
        "(LET RECURSIVE G(_) G(k) == IF k = 0 THEN x ELSE G(k - 1) + 1 IN G(3)) = 4",
        "FoldSet(LAMBDA a, b : a + b + Fac(a), 0, {x, 3}) = 11",
        "Top(2) = 5 - x",
    ]);
}

/// Recursive definitions that reach one another, so that a function reaches
/// itself through an operator (#3147).
#[test]
fn definitions_that_reach_one_another_are_looked_into_once() {
    for claim in [
        // An operator and a function in it.
        r"(LET RECURSIVE G(_) G(a) == IF a = 0 THEN x ELSE LET u[c \in 0..2] == IF c = 0 THEN G(a - 1) ELSE u[c - 1] + 1 IN u[2] IN G(2)) = 5",
        // An operator, a function in it and an operator in that.
        r"(LET RECURSIVE G(_) G(a) == IF a = 0 THEN x ELSE LET u[c \in 0..2] == IF c = 0 THEN LET RECURSIVE H(_) H(b) == IF b = 0 THEN G(a - 1) ELSE H(b - 1) + 1 IN H(2) ELSE u[c - 1] + 1 IN u[2] IN G(2)) = 9",
        // An operator, a function in it and a function in that.
        r"(LET RECURSIVE G(_) G(a) == IF a = 0 THEN x ELSE LET u[c \in 0..2] == IF c = 0 THEN LET w[d \in 0..1] == IF d = 0 THEN G(a - 1) ELSE w[d - 1] + 1 IN w[1] ELSE u[c - 1] + 1 IN u[2] IN G(2)) = 7",
        // Three operators that call one another, and a function in the first.
        r"(LET RECURSIVE A(_), B(_), C(_) A(n) == IF n = 0 THEN x ELSE LET f[c \in 0..1] == IF c = 0 THEN B(n - 1) ELSE f[c - 1] + 1 IN f[1] B(n) == IF n = 0 THEN x ELSE C(n - 1) + 1 C(n) == IF n = 0 THEN x ELSE A(n - 1) + 1 IN A(3)) = 4",
    ] {
        holds(&PASSED, claim, &[false, true]);
        holds(&PLACES[0], claim, &[false, true]);
    }
}

/// A call inside an argument of a property is looked into where the property
/// is planned and again where its counterexample is checked.
#[test]
fn a_call_in_a_passed_formula_is_evaluated() {
    for claim in [
        "(LET RECURSIVE G(_) G(k) == IF k = 0 THEN x = 1 ELSE G(k - 1) IN G(2))",
        "Fac(x) = 1",
        "FoldSet(Plus, 0, {1, 5}) = 6",
        "FoldC(x, {1, 5}) = 8",
    ] {
        holds(&PASSED, claim, &[false, true]);
    }
    let configured = Place {
        text: &format!("CONSTANT Cf(_, _)\n{}", PASSED.text),
        check: "SPECIFICATION Spec\nPROPERTY Pr\nCONSTANT Cf <- Plus",
        ends: PASSED.ends,
    };
    holds(&configured, "FoldSet(Cf, 0, {1, 5}) = 6", &[false, true]);
}

/// A property that is an action holds where some step satisfies it; TLC stops
/// at start-up (D-048). The action stands only in the definition `a`, which the
/// operator given to `FoldSet` reads.
#[test]
fn an_operator_argument_reads_an_action_that_a_name_stands_for() {
    for (sum, exit) in [(10, 0), (11, 13)] {
        let text = format!(
            "Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == <>(LET a == x' IN FoldSet(LAMBDA u, v : u + v + a, 0, {{1, 5}}) = {sum})"
        );
        let got = run(&text, "SPECIFICATION Spec\nPROPERTY Pr", false);
        assert_eq!((got.exit, got.distinct), (exit, Some(3)), "{}", got.message);
        if exit != 0 {
            assert_eq!(got.validation, "valid");
        }
    }
}

/// `--compat=tlc` reports TLC's start-up error for an action that stands in
/// the property. Where only a definition beside it is one, it does not know
/// whether the property reads it, and refuses by name.
#[test]
fn compat_does_not_guess_whether_a_definition_is_read() {
    let text = "Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == <>(LET a == x' IN Fac(a) = 2)";
    let got = run(text, "SPECIFICATION Spec\nPROPERTY Pr", true);
    assert_eq!(got.exit, 3, "{}", got.message);
}

/// Inside `ENABLED`, a next state that a name brings in from outside stays
/// refused by name.
#[test]
fn a_held_action_inside_enabled_is_still_refused() {
    for form in ["Fac(p) = 2", "FoldSet(Plus, p, {1}) = 3"] {
        for not in ["", "~"] {
            let text = format!(
                "E(p) == ENABLED (x' = x + 1 /\\ {form})\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == []<><<{not}E(x')>>_x"
            );
            for compat in [false, true] {
                let got = run(&text, "SPECIFICATION Spec\nPROPERTY Pr", compat);
                assert_eq!(got.exit, 3, "{text}\n{}", got.message);
            }
        }
    }
}

/// A recursion deeper than planning unfolds: 150 calls. Core compiles the
/// next-state relation and invariants, and allows 64 activations there.
#[test]
fn a_deep_recursive_let_operator_is_evaluated() {
    let claim = "(LET RECURSIVE G(_) G(k) == IF k = 0 THEN x = 1 ELSE G(k - 1) IN G(150))";
    for place in PLACES[..2].iter().chain([&PASSED]) {
        holds(place, claim, &[false, true]);
    }
}

#[test]
fn operators_that_a_definition_receives_are_applied() {
    hold(&[
        "Ap(LAMBDA f : f[x], Tot) = 2",
        "Ap(LAMBDA f : f[2] + x, Con) = 3",
        "Ap(LAMBDA a : Ap(LAMBDA f : f[1], Tot) + a, x) = 3",
        "Ap(Fac, x) = 1",
        "Ap(Down, x) = <<1>>",
        "Ap(LAMBDA a : FoldC(a, {1, 5}), x) = 8",
        "Ap(LAMBDA a : SumR({a, x, 5}), 3) = 9",
    ]);
}

#[test]
fn an_instance_reads_its_own_substitutions() {
    hold(&[
        "I1!Sum(3) = 4",
        "I1!Rc(2) = 4",
        "I2!Rc(2) = 7",
        "I2!Up(2) = 7",
        "I3(x)!Ho = 8",
    ]);
}

/// Core does not know what a substituted operator with a recursive `LET` does
/// where it compiles the prime, so there it refuses by name.
#[test]
fn a_fold_that_applies_a_substituted_recursive_operator_is_evaluated_or_refused() {
    for place in &PLACES[..3] {
        holds(place, "I1!Ho = 9", &[false, true]);
    }
    for claim in ["I1!Ho = 9", "~(I1!Ho = 9)"] {
        let got = run(&PLACES[5].text.replace('@', claim), PLACES[5].check, false);
        assert_eq!(got.exit, 3, "{}", got.message);
        assert!(
            got.message.contains("may have an effect under a prime"),
            "{}",
            got.message
        );
    }
}

/// A recursive action defined in a `LET`, passed to an operator or taken from
/// an instance is fair as any other action: with weak fairness of the step
/// `x` reaches 2, and with that of the first step only it need not.
#[test]
fn recursive_actions_are_fair() {
    for (definitions, fair, limit) in [
        (
            "A(n, m) == LET RECURSIVE B(_) B(k) == IF k = 0 THEN x < m /\\ x' = x + 1 ELSE B(k - 1) IN B(n)",
            "A(x, @)",
            [2, 1],
        ),
        (
            "Do(G(_), v) == G(v)\nRECURSIVE A(_)\nA(k) == IF k = 0 THEN x < @ /\\ x' = x + 1 ELSE A(k - 1)",
            "Do(A, x)",
            [2, 1],
        ),
        ("S == INSTANCE Step WITH v <- x", "S!A(x, @)", [2, 1]),
    ] {
        for (limit, exit) in [(limit[0], 0), (limit[1], 13)] {
            let text = format!(
                "{definitions}\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x({fair})\nPr == <>(x = 2)"
            )
            .replace('@', &limit.to_string());
            for compat in [false, true] {
                let got = run(&text, "SPECIFICATION Spec\nPROPERTY Pr", compat);
                assert_eq!(
                    (got.exit, got.distinct),
                    (exit, Some(3)),
                    "{text}\n{}",
                    got.message
                );
            }
        }
    }
}

/// The next state read inside the call: by an operator, an argument, a
/// captured value or a substitution. The claims are about the step from
/// `x = 1` to `x = 2` and stand in `<>[][x = 1 => (@)]_x` and in a fair action.
#[test]
fn a_call_that_reads_the_next_state_is_an_action() {
    let step = [
        Place {
            text: "Next == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == []<><<x = 1 => (@)>>_x",
            check: "SPECIFICATION Spec\nPROPERTY Pr",
            ends: [(13, 3), (13, 3)],
        },
        Place {
            text: "Next == x < 2 /\\ x' = x + 1\nA == Next /\\ (x = 1 => (@))\nSpec == Init /\\ [][Next]_x /\\ WF_x(A)\nPr == <>(x = 2)",
            check: "SPECIFICATION Spec\nPROPERTY Pr",
            ends: [(0, 3), (13, 3)],
        },
    ];
    for claim in [
        "SumSet({x, x'}) = 3",
        "FoldSet(LAMBDA a, b : a + b + x', 0, {1, 5}) = 10",
        "FoldP(x, {1, 5}) = 10",
        "FoldC(x', {1, 5}) = 10",
        "Fac(x') = 2",
        "FacC(x, x') = 4",
        "Ap(LAMBDA a : FoldC(a, {1, 5}), x') = 10",
        "I1!Rc(x') = 4",
        "I3(x')!Sum(3) = 5",
    ] {
        for place in &step {
            holds(place, claim, &[false, true]);
        }
    }
}

/// TLC takes these for constants, evaluates them at start-up without a state
/// and stops, exit 151 (D-048). `x` is 1 where the claim is about it.
#[test]
fn a_variable_that_only_an_operator_argument_reads_is_read_in_each_state() {
    for claim in [
        "Sum2(LAMBDA a : a * x, {1, 5}) = 6",
        "Sum2(LAMBDA a : a + x, {1, 5}) = 8",
    ] {
        for place in &PLACES[..2] {
            holds(place, claim, &[false, true]);
        }
    }
}

/// An effect, or a read of the checker's state, stays refused by name.
#[test]
fn an_effect_is_still_refused() {
    for (claim, live, primed) in [
        (
            "FoldSet(LAMBDA a, b : IF PrintT(a) THEN a + b ELSE 0, 0, {1, x}) = 1",
            "PrintT",
            "may have an effect under a prime",
        ),
        (
            "FoldSet(LAMBDA a, b : a + b + Hidden(1), 0, {1, x}) = 2",
            "PrintT",
            "under a prime",
        ),
        (
            "(LET RECURSIVE G(_) G(k) == IF k = 0 THEN TLCGet(\"level\") ELSE G(k - 1) IN G(1)) = 2",
            "TLCGet",
            "TLCGet",
        ),
    ] {
        for claim in [claim.to_owned(), format!("~({claim})")] {
            for compat in [false, true] {
                for (place, named) in [(&PLACES[0], live), (&PLACES[5], primed)] {
                    let got = run(&place.text.replace('@', &claim), place.check, compat);
                    assert_eq!(got.exit, 3, "{claim}: {}", got.message);
                    assert!(got.message.contains(named), "{claim}: {}", got.message);
                }
            }
        }
    }
}
