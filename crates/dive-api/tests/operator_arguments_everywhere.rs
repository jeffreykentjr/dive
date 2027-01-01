//! Calls that are evaluated whole: operators of the standard modules that take
//! an operator, such as `FoldSet`, and recursive operators defined in a `LET`.
//! They stand under a prime (#2948).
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

/// A place for a claim, and the exit code and distinct states of TLC for a
/// true claim and for its negation.
struct Place {
    text: &'static str,
    check: &'static str,
    ends: [(i32, u64); 2],
}

/// The claim is about the state `x = 1`.
const PLACES: &[Place] = &[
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
fn holds(place: &Place, claim: &str, profiles: &[bool]) {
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

#[test]
fn operators_that_a_definition_receives_are_applied() {
    hold(&[
        "Ap(LAMBDA f : f[x], Tot) = 2",
        "Ap(LAMBDA f : f[2] + x, Con) = 3",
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
fn a_fold_that_applies_a_substituted_recursive_operator_is_refused() {
    for claim in ["I1!Ho = 9", "~(I1!Ho = 9)"] {
        let got = run(&PLACES[0].text.replace('@', claim), PLACES[0].check, false);
        assert_eq!(got.exit, 3, "{}", got.message);
        assert!(
            got.message.contains("may have an effect under a prime"),
            "{}",
            got.message
        );
    }
}

/// An effect, or a read of the checker's state, stays refused by name.
#[test]
fn an_effect_is_still_refused() {
    for (claim, primed) in [
        (
            "FoldSet(LAMBDA a, b : IF PrintT(a) THEN a + b ELSE 0, 0, {1, x}) = 1",
            "may have an effect under a prime",
        ),
        (
            "FoldSet(LAMBDA a, b : a + b + Hidden(1), 0, {1, x}) = 2",
            "under a prime",
        ),
        (
            "(LET RECURSIVE G(_) G(k) == IF k = 0 THEN TLCGet(\"level\") ELSE G(k - 1) IN G(1)) = 2",
            "TLCGet",
        ),
    ] {
        for claim in [claim.to_owned(), format!("~({claim})")] {
            for compat in [false, true] {
                let place = &PLACES[0];
                let got = run(&place.text.replace('@', &claim), place.check, compat);
                assert_eq!(got.exit, 3, "{claim}: {}", got.message);
                assert!(got.message.contains(primed), "{claim}: {}", got.message);
            }
        }
    }
}
