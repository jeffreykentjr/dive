//! Functions that are no sequences: the members of a set of them in `\E`,
//! `\A`, a filter, a set map and `CHOOSE`.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Status, Strategy};
use symbolic_golden::{Checked, number};

const CORPUS: &str = "symbolic-function-sets";
const MODELS: &[&str] = &["Leaders", "Leaders/LeadersShared"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn module(claim: &str) -> String {
    format!(
        "---- MODULE Model ----\nEXTENDS Integers, FiniteSets\nVARIABLES s, n\n\
         Init == s \\in SUBSET {{\"a\", \"b\"}} /\\ n \\in 0..2\n\
         Next == UNCHANGED <<s, n>>\nIn(e, S) == e \\in S\nInv == {claim}\n====\n"
    )
}

/// Each claim holds in every state, so its opposite is violated.
#[test]
fn a_claim_about_the_functions_of_a_set_and_its_opposite() -> Checked {
    for claim in [
        // The domain or the range depends on the state.
        r"\E f \in [s -> 0..1] : \A k \in s : f[k] = 1",
        r"\A f \in [s -> 0..n] : DOMAIN f = s",
        r"(\E f, g \in [s -> 0..n] : f # g) <=> (s # {} /\ n > 0)",
        r#"(\E f \in [{"a", "b"} -> 1..n] : TRUE) <=> n > 0"#,
        // A filter that leaves results out argument by argument.
        r"\A f \in {g \in [s -> 0..2] : \A k \in s : g[k] > n} : \A k \in s : f[k] > n",
        r"(\E f \in {g \in [s -> 0..2] : \A k \in DOMAIN g : g[k] > n} : TRUE) <=> (s = {} \/ n < 2)",
        r"\A f \in {g \in [s -> 0..2] : (\A k \in s : g[k] > 0) /\ \A j, k \in s : g[j] = g[k]} :
            Cardinality({f[k] : k \in s}) < 2",
        // One that reads the function at another argument than the bound one.
        r"\E f \in {g \in [s -> 0..1] : \A k \in DOMAIN g : \A j \in s : g[j] = g[k]} : TRUE",
        r"\E f \in {g \in [s -> 0..1] : \A k \in DOMAIN g : g[k] = 1 /\ Cardinality(DOMAIN g) = Cardinality(s)} : TRUE",
        // A filtered set as a value.
        r"Cardinality({g \in [s -> 0..1] : \A k \in s : g[k] = 1}) = 1",
        r"({g \in [s -> 0..1] : \A k \in s : g[k] = 2} = {}) <=> s # {}",
        r"{g \in [s -> 0..2] : \A k \in s : g[k] > n} = {g \in [s -> 1..2] : \A k \in DOMAIN g : g[k] > n}",
        r#"([k \in {"a", "b"} |-> 1] \in {g \in [{"a", "b"} -> 0..2] : \A k \in DOMAIN g : g[k] > n}) <=> n = 0"#,
        r#"In([k \in {"a", "b"} |-> 1], {g \in [{"a", "b"} -> 0..2] : \A k \in DOMAIN g : g[k] > n}) <=> n = 0"#,
        // The first function that satisfies a predicate.
        r#"(CHOOSE f \in [{"a", "b"} -> 0..2] : f["a"] + f["b"] = n)["b"] = n"#,
        r#"(CHOOSE f \in [{"b", "a"} -> SUBSET {1, 2}] : f["a"] # f["b"])["a"] = n .. 0 \ {0}"#,
        r"Cardinality({{f[k] : k \in s} : f \in [s -> 1..2]}) = (IF s = {} THEN 1 ELSE IF Cardinality(s) = 1 THEN 2 ELSE 3)",
    ] {
        for (claim, holds) in [(claim.to_owned(), true), (format!("~({claim})"), false)] {
            let (core, status, row) =
                symbolic_golden::inline("function-sets", &module(&claim), CONFIG)?;
            let expected = if holds {
                ("success", Status::Success)
            } else {
                ("invariant-violation", Status::Violation)
            };
            assert_eq!(core["verdict"], expected.0, "{claim}: {core}");
            assert_eq!(status, expected.1, "{claim}: {row:?}");
        }
    }
    Ok(())
}

/// A filter that leaves results out argument by argument lists few of the
/// 4^9 functions, more than a binder takes.
#[test]
fn a_filter_is_read_argument_by_argument() -> Checked {
    let keys = ('a'..='i')
        .map(|key| format!("\"{key}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let module = |filter: &str| {
        module(&format!(
            "\\A f \\in {{g \\in [{{{keys}}} -> 0..3] : {filter}}} : f[\"a\"] = n"
        ))
    };
    let narrow = module(r"\A k \in DOMAIN g : g[k] = n");
    let (status, row) =
        symbolic_golden::strategy("function-filter", &narrow, CONFIG, Strategy::Symbolic)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(number(&row, "distinct"), Some(12), "{row:?}");
    let opposite = module(r"\A k \in DOMAIN g : g[k] = 2 - n");
    let (status, row) =
        symbolic_golden::strategy("function-filter", &opposite, CONFIG, Strategy::Symbolic)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    Ok(())
}

/// An error in the condition is never left out, also where an earlier part
/// of it decides most functions.
#[test]
fn a_filter_that_fails_is_not_success() -> Checked {
    for claim in [
        r#"\A f \in {g \in [{"a", "b"} -> 0..1] : \A k \in DOMAIN g : 1 \div g[k] = 1} : f["a"] = 1"#,
        r#"\A f \in {g \in [{"a", "b"} -> 0..1] : (\A k \in DOMAIN g : g[k] = 1) /\ 1 \div (g["a"] - 1) = 0} : TRUE"#,
    ] {
        let (core, status, row) =
            symbolic_golden::inline("function-filter-error", &module(claim), CONFIG)?;
        assert_ne!(core["verdict"], "success", "{claim}: {core}");
        assert_ne!(status, Status::Success, "{claim}: {row:?}");
    }
    Ok(())
}

/// Only the conjuncts before the first one without a value leave results
/// out. TLC reads them in this order for each function, so a later one that
/// no function satisfies hides no error, and an earlier one does.
#[test]
fn a_filter_stops_at_its_first_conjunct_that_fails() -> Checked {
    let fails = r#"(\A k \in DOMAIN g : k = "b" => 1 \div g[k] = 1)"#;
    let never = r"(\A k \in DOMAIN g : g[k] = 7 + n)";
    let small = r"(\A k \in DOMAIN g : g[k] < 3)";
    for (filter, answered) in [
        (format!("{fails} /\\ {never}"), false),
        (format!("{small} /\\ {fails} /\\ {never}"), false),
        (format!("{small} /\\ ({fails} /\\ {never})"), false),
        (format!(r#"1 \div g["b"] = 1 /\ {never}"#), false),
        (format!("{never} /\\ {fails}"), true),
        (format!("{small} /\\ {never} /\\ {fails}"), true),
        (
            format!(r"(\A k \in DOMAIN g : g[k] = 1) /\ {fails} /\ {never}"),
            true,
        ),
    ] {
        let claim = format!(r#"Cardinality({{g \in [{{"a", "b"}} -> 0..2] : {filter}}}) < 2"#);
        for (claim, holds) in [(claim.clone(), true), (format!("~({claim})"), false)] {
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                symbolic_golden::paths(),
            ] {
                let (status, row) = symbolic_golden::strategy(
                    "function-filter-order",
                    &module(&claim),
                    CONFIG,
                    strategy,
                )?;
                if answered {
                    let expected = if holds {
                        Status::Success
                    } else {
                        Status::Violation
                    };
                    assert_eq!(status, expected, "{claim}: {row:?}");
                } else if status != Status::Unsupported {
                    let verdict = row.get("verdict").and_then(Json::as_str);
                    assert_eq!(verdict, Some("evaluation-error"), "{claim}: {row:?}");
                }
            }
        }
    }
    Ok(())
}
