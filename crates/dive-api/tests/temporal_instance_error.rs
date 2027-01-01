//! An evaluation error that only dive's own search for a next state has is a
//! refusal by name, never an error of the specification (#3038). An error the
//! specification has is still reported.
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, one worker.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::Value;

/// Checks `property` of the instance `I` that puts 0 for `v`, whose `Q` is
/// `question`, and gives the exit code and the report.
fn check(question: &str, config: &str, property: &str, workers: usize) -> (i32, Value) {
    let default = CheckRequest {
        workers: Some(workers),
        ..CheckRequest::default()
    };
    check_as(question, "v <- 0, w <- x", config, property, default)
}

/// [`check`] with the instance's `bindings` and the options of `request`.
fn check_as(
    question: &str,
    bindings: &str,
    config: &str,
    property: &str,
    request: CheckRequest,
) -> (i32, Value) {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-instance-error-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    std::fs::write(
        dir.join("G.tla"),
        format!("---- MODULE G ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nVARIABLES v, w\nQ == {question}\n====\n"),
    )
    .expect("module");
    let file = dir.join("M.tla");
    std::fs::write(
        &file,
        format!(
            r"---- MODULE M ----
EXTENDS Integers
VARIABLES x, n
I == INSTANCE G WITH {bindings}
Init == x = 0 /\ n = 0
Next == x' = 1 - x /\ n' = IF n < 3 THEN n + 1 ELSE 2
Spec == Init /\ [][Next]_<<x, n>> /\ WF_<<x, n>>(Next)
Bad == n # 0
P == {property}
====
"
        ),
    )
    .expect("module");
    let cfg = file.with_extension("cfg");
    std::fs::write(
        &cfg,
        format!("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n{config}"),
    )
    .expect("cfg");
    let request = CheckRequest {
        config: Some(cfg),
        file,
        ..request
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    (
        report.exit_code_for(ExitConvention::Tlc).into(),
        report.to_json(),
    )
}

/// Questions that have a value in TLA+, and whose search in dive reads `v'`
/// before it has a value or meets a set it cannot enumerate. TLC answers the
/// first two, as it reads `v'` as 0, and has an error of its own in the others.
const SEARCHED: [&str; 4] = [
    "LET s == [a |-> v] IN ENABLED (s.a' = 0)",
    "LET s == v IN LET t(k) == s IN ENABLED (t(0)' = 0)",
    "LET s == <<v, w>> IN ENABLED (s[1]' = 0)",
    r"ENABLED (v' \in Nat)",
];

/// How a property asks: always, and only after a later state.
const PLACES: [&str; 3] = ["[]<>(@)", "(n = 2) ~> (@)", r"[]<>(x = 5 \/ (@))"];

#[test]
fn an_error_of_the_search_for_a_next_state_is_a_refusal() {
    for question in SEARCHED {
        for place in PLACES {
            for claim in ["I!Q", "~I!Q"] {
                for workers in [1, 4] {
                    let property = place.replace('@', claim);
                    let at = format!("{question} in {property} at {workers} workers");
                    let (exit, report) = check(question, "PROPERTY P\n", &property, workers);
                    assert_eq!(exit, 3, "{at}: {report}");
                    let text = report.to_string();
                    assert!(
                        text.contains("ENABLED of an action")
                            || text.contains("searched a next state"),
                        "{at}: {text}"
                    );
                }
            }
        }
    }
}

#[test]
fn the_refusal_names_the_primed_expression() {
    let (_, report) = check(SEARCHED[0], "PROPERTY P\n", "[]<>I!Q", 1);
    let text = report.to_string();
    assert!(
        text.contains("reads v' before it gives v' a value, at line 4, col"),
        "{text}"
    );
}

#[test]
fn an_invariant_is_refused_too() {
    for claim in ["I!Q", "~I!Q"] {
        let (exit, report) = check(SEARCHED[0], "INVARIANT P\n", claim, 1);
        assert_eq!(exit, 3, "{claim}: {report}");
    }
}

/// An error of another check does not note a temporal property whose value
/// only dive cannot give.
#[test]
fn such_an_error_is_no_note() {
    let config = "INVARIANT Bad\nPROPERTY P\n";
    for (question, noted) in [(SEARCHED[0], false), ("[a |-> w].b = 0", true)] {
        for claim in ["I!Q", "~I!Q"] {
            let (exit, report) = check(question, config, &format!("<>[]({claim})"), 1);
            assert_eq!(exit, 12, "{question} {claim}: {report}");
            let note = &report["initial_property_error"];
            assert_eq!(note.is_object(), noted, "{question} {claim}: {report}");
        }
    }
}

/// The action has no value here whatever its next state: TLC exits 255 or 75.
#[test]
fn an_error_of_the_specification_is_reported() {
    for question in [
        "ENABLED (w' = [a |-> w].b)",
        r"ENABLED (w' = 1 \div (w - w))",
        "ENABLED (w' = CASE w = 7 -> 1)",
        r"ENABLED (w' = 1) /\ [a |-> w].b = 1",
    ] {
        for place in PLACES {
            for claim in ["I!Q", "~I!Q"] {
                let property = place.replace('@', claim);
                let (exit, report) = check(question, "PROPERTY P\n", &property, 1);
                let at = format!("{question} in {property}: {report}");
                assert!(matches!(exit, 255 | 75), "{exit} {at}");
                assert_eq!(report["counterexample"]["validation"], "valid", "{at}");
            }
        }
    }
}

/// Parts without a value, one for each code an evaluation error has here, with
/// that code.
const PARTS: [(&str, u64); 20] = [
    ("[a |-> w].b = 1", 1000),
    ("<<1>>[2] = 1", 1000),
    ("5", 1000),
    (r#""a" + 1 = 1"#, 1000),
    ("(CASE w = 7 -> TRUE)", 1000),
    ("(IF 5 THEN TRUE ELSE TRUE)", 1000),
    (r"(CHOOSE k \in {1} : k = 2) = 1", 1000),
    (r"\E k \in Nat : k < 0", 1000),
    (r"Nat \subseteq {1}", 1000),
    ("[5 EXCEPT ![1] = 2] = 1", 1000),
    (r#"Assert(FALSE, "no")"#, 2132),
    (r"1 % (w - w) = 1", 2169),
    ("Permutations(1) = 1", 2176),
    (r"1 \div (w - w) = 1", 2179),
    ("0 ^ (w - w) = 1", 2180),
    ("Cardinality(1) = 1", 2181),
    ("Append(1, 2) = 1", 2182),
    ("SubSeq(<<1>>, 0, 1) = 1", 2183),
    ("Head(<<>>) = 1", 2184),
    ("Len(1) = 1", 2283),
];

/// TLC ends with the error in both forms. In the second one dive reaches it
/// only for a `v'` that it tries, and the instance puts 0 for `v`.
#[test]
fn every_kind_of_error_is_reported_or_refused_by_whose_it_is() {
    for (part, code) in PARTS {
        for workers in [1, 4] {
            let own = format!(r"ENABLED (w' = 1 /\ ({part}))");
            let (exit, report) = check(&own, "PROPERTY P\n", "[]<>I!Q", workers);
            let at = format!("{own}: {report}");
            assert_eq!(exit, if code == 2132 { 14 } else { 255 }, "{at}");
            assert_eq!(report["tlc"]["code"], code, "{at}");
            assert_eq!(report["counterexample"]["validation"], "valid", "{at}");

            let searched = format!(r"ENABLED (v' = 1 /\ ({part}))");
            let (exit, report) = check(&searched, "PROPERTY P\n", "[]<>I!Q", workers);
            let at = format!("{searched}: {report}");
            assert_eq!(exit, 3, "{at}");
            assert!(at.contains("searched a next state"), "{at}");
        }
    }
}

/// An error that every next state meets is the specification's, also where the
/// search meets it after it gave a primed variable a value.
#[test]
fn an_error_in_every_next_state_is_reported() {
    for question in [
        r"ENABLED (w' = 1 /\ [a |-> w'].b = 1)",
        r"ENABLED (w' \in {0, 1} /\ 1 \div (w' - w') = 1)",
        r"ENABLED (v' = 1 /\ w' = Head(<<>>))",
        r"ENABLED ((w' = 0 /\ Head(<<>>) = 1) \/ (w' = 1 /\ Head(<<>>) = 1))",
        "ENABLED (w' = CHOOSE k \\in Nat : k = 0)",
        r"ENABLED (w' \in {k \in {0, 1} : 1 \div k = 1})",
    ] {
        let request = CheckRequest::default();
        let (exit, report) = check_as(
            question,
            "v <- n, w <- x",
            "PROPERTY P\n",
            "[]<>I!Q",
            request,
        );
        assert_eq!(exit, 255, "{question}: {report}");
        assert_eq!(report["counterexample"]["validation"], "valid", "{report}");
    }
}

/// Every variable of the instance is a constant, so dive tries each value of
/// a primed one itself. An error met before the first is the specification's.
#[test]
fn an_instance_of_constants_asks_the_same() {
    for (question, exit) in [
        ("LET s == [a |-> v] IN ENABLED (s.a' = 0)", 3),
        ("ENABLED ((v + w)' = 1)", 3),
        (r"ENABLED (w' = 1 /\ [a |-> 1].b = 1)", 3),
        ("ENABLED (w' = [a |-> w].b)", 255),
        ("ENABLED (v' = 1)", 0),
    ] {
        let request = CheckRequest::default();
        let bindings = "v <- 0, w <- 1";
        let (actual, report) = check_as(question, bindings, "PROPERTY P\n", "[]<>I!Q", request);
        assert_eq!(actual, exit, "{question}: {report}");
    }
}

/// A fairness condition asks `ENABLED` too, in a property and in the
/// specification. In an action property the `ENABLED` of such an instance is
/// refused before it is evaluated.
#[test]
fn fairness_and_action_properties_blame_no_search() {
    for (question, exit) in [
        ("WF_v(LET s == [a |-> v] IN s.a' = 0)", 3),
        ("WF_<<v, w>>((v + w)' = 1)", 3),
        (r"WF_v(v' = 1 /\ [a |-> 1].b = 1)", 3),
        (r"WF_w(w' = 1 /\ [a |-> 1].b = 1)", 255),
        ("SF_w(w' = [a |-> w].b)", 255),
    ] {
        for property in ["I!Q", "I!Q => <>(n = 2)"] {
            let (actual, report) = check(question, "PROPERTY P\n", property, 1);
            assert_eq!(actual, exit, "{question} in {property}: {report}");
        }
    }
    for question in SEARCHED {
        for property in ["[][I!Q]_<<x, n>>", "[]<><<I!Q>>_<<x, n>>"] {
            let (exit, report) = check(question, "PROPERTY P\n", property, 1);
            assert_eq!(exit, 3, "{question} in {property}: {report}");
        }
    }
}

/// `--compat=tlc` refuses these questions by name too.
#[test]
fn the_tlc_profile_refuses_these_questions() {
    for question in SEARCHED {
        for claim in ["I!Q", "~I!Q"] {
            let request = CheckRequest {
                compat_tlc: true,
                ..CheckRequest::default()
            };
            let bindings = "v <- 0, w <- x";
            let property = format!("[]<>({claim})");
            let (exit, report) = check_as(question, bindings, "PROPERTY P\n", &property, request);
            assert_eq!(exit, 3, "{question}: {report}");
        }
    }
}
