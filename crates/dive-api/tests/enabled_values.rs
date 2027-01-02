//! `ENABLED A` as a value in temporal properties and fair actions: compared,
//! as the guard of an `IF` or a `CASE`, in a set, and passed to an operator
//! (#2974).
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, with the pinned community modules.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::sync::atomic::{AtomicU32, Ordering};

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};

const MODULE: &str = r"---- MODULE M ----
EXTENDS Integers, FiniteSets
VARIABLE x
N1 == x < 1 /\ x' = x + 1
N2 == x < 2 /\ x' = x + 1
E1 == ENABLED N1
H(b) == b = (x < 1)
H2(b, c) == IF b THEN c ELSE ~c
Ap(op(_), v) == op(v)
Px(p) == p'
PxE(p) == (\E b \in {p} : b)'
ThruP(op(_), v) == op(v)'
I(p) == INSTANCE Inner WITH u <- p
RECURSIVE R(_)
R(k) == IF k = 0 THEN ENABLED N1 ELSE R(k - 1)
Next == x < 2 /\ x' = x + 1
Init == x = 0
";

const INNER: &str = r"---- MODULE Inner ----
VARIABLE u
Later == u'
LaterIn == (\E b \in {u} : b)'
====
";

/// A property, and the exit codes of TLC for a claim that is true where
/// `x = 1` and for its negation.
const PLACES: &[(&str, [i32; 2])] = &[
    (
        "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == <>(x = 1 /\\ (@))",
        [0, 13],
    ),
    (
        "T(p) == <>(x = 1 /\\ p)\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == T(@)",
        [0, 13],
    ),
    (
        "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == (x = 1) ~> (x = 1 /\\ (@))",
        [0, 13],
    ),
    (
        "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == [][x = 1 => (@)]_x",
        [0, 13],
    ),
    (
        "A == (x = 1 => (@)) /\\ Next\nSpec == Init /\\ [][Next]_x /\\ WF_x(A)\nPr == <>(x = 2)",
        [0, 13],
    ),
];

struct Run {
    exit: i32,
    validation: String,
    message: String,
}

fn run(text: &str, compat_tlc: bool) -> Run {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-enabled-values-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(&file, format!("{MODULE}{text}\n====\n")).expect("module");
    std::fs::write(dir.join("Inner.tla"), INNER).expect("instance");
    let config = dir.join("M.cfg");
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nPROPERTY Pr\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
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
        validation: doc["counterexample"]["validation"]
            .as_str()
            .unwrap_or_default()
            .to_owned(),
        message: doc["message"].as_str().unwrap_or_default().to_owned(),
    }
}

/// Every claim is true where `x = 1`. It and its negation end as on TLC.
fn hold(claims: &[&str]) {
    for claim in claims {
        for (place, ends) in PLACES {
            for (claim, exit) in [
                ((*claim).to_owned(), ends[0]),
                (format!("~({claim})"), ends[1]),
            ] {
                let text = place.replace('@', &claim);
                for compat in [false, true] {
                    let got = run(&text, compat);
                    let at = format!("{text}\ncompat {compat}: {}", got.message);
                    assert_eq!(got.exit, exit, "{at}");
                    if exit != 0 {
                        assert_eq!(got.validation, "valid", "{at}");
                    }
                }
            }
        }
    }
}

#[test]
fn enabled_is_compared() {
    hold(&[
        "(ENABLED N1) = (x < 1)",
        "(ENABLED N2) # (ENABLED N1)",
        "(ENABLED N1) \\in {FALSE}",
        "<<ENABLED N1, ENABLED N2>> = <<FALSE, TRUE>>",
        "H(ENABLED N1)",
        "R(2) = (x < 1)",
    ]);
}

#[test]
fn enabled_guards_a_value() {
    hold(&[
        "IF ENABLED N1 THEN x < 1 ELSE x >= 1",
        "(IF ENABLED N2 THEN 1 ELSE 0) = x",
        "(CASE ENABLED N1 -> 1 [] OTHER -> 2) = 2",
        "IF E1 THEN x < 1 ELSE x > 0",
        "H2(ENABLED N1, x < 1)",
        "LET e == ENABLED N1 IN IF e THEN x < 1 ELSE TRUE",
        // Only the branch the guard selects has to have a value.
        "IF ENABLED N1 THEN x < 1 ELSE 1 \\div x = 1",
    ]);
}

#[test]
fn enabled_is_an_element() {
    hold(&[
        "\\E b \\in {ENABLED N2} : b",
        "Cardinality({i \\in {1, 2} : ENABLED (x' = i /\\ x < i)}) = 1",
        "[a \\in {1} |-> ENABLED N2][1] = TRUE",
        "\\A b \\in {ENABLED N1}, c \\in {x < 1} : b = c",
        "(CHOOSE b \\in BOOLEAN : b = ENABLED N1) = FALSE",
    ]);
}

/// `ENABLED` chooses between temporal formulas.
#[test]
fn enabled_guards_a_temporal_formula() {
    for (property, exit) in [
        ("IF ENABLED N1 THEN <>(x = 2) ELSE [](x > 5)", 0),
        ("IF ENABLED N1 THEN <>(x = 5) ELSE <>(x = 2)", 13),
        (
            "IF \\E b \\in {ENABLED N1} : b THEN <>(x = 5) ELSE <>(x = 2)",
            13,
        ),
        ("[](IF ENABLED N1 THEN <>(x = 1) ELSE <>[](x = 2))", 0),
        ("[](IF ENABLED N1 THEN <>(x = 1) ELSE <>(x = 1))", 13),
    ] {
        let text = format!("Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == {property}");
        for compat in [false, true] {
            let got = run(&text, compat);
            assert_eq!(got.exit, exit, "{text}\ncompat {compat}: {}", got.message);
        }
    }
}

/// Where a prime can reach the `ENABLED`, through a name, a bound, an operator
/// or an instance, dive refuses by name and never answers.
#[test]
fn enabled_under_a_prime_is_refused() {
    for form in [
        "Px(ENABLED N1)",
        "PxE(ENABLED N1)",
        "ThruP(LAMBDA b : b => x < 1, ENABLED N1)",
        "I(ENABLED N1)!Later",
        "I(ENABLED N1)!LaterIn",
        "(IF ENABLED N1 THEN 1 ELSE 0)' = 0",
        "LET w == ENABLED N1 IN (IF w' THEN x' < 1 ELSE x' > 0)",
    ] {
        for not in ["", "~"] {
            let text = format!(
                "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == []<><<x = 1 => {not}({form})>>_x"
            );
            for compat in [false, true] {
                let got = run(&text, compat);
                assert_eq!(got.exit, 3, "{text}\ncompat {compat}: {}", got.message);
            }
        }
    }
}

/// Recursion in a `LET` is evaluated whole, where no `ENABLED` is looked for.
#[test]
fn enabled_in_a_local_recursion_is_refused() {
    for form in [
        "LET RECURSIVE G(_) G(k) == IF k = 0 THEN ENABLED N1 ELSE G(k - 1) IN G(2)",
        "LET f[k \\in 0..2] == IF k = 0 THEN ENABLED N1 ELSE f[k - 1] IN f[2]",
    ] {
        for not in ["", "~"] {
            let text = format!(
                "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nPr == <>(x = 1 /\\ {not}({form}))"
            );
            for compat in [false, true] {
                let got = run(&text, compat);
                assert_eq!(got.exit, 3, "{text}\n{}", got.message);
            }
        }
    }
}
