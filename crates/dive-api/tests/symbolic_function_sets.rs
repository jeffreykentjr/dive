//! Functions that are no sequences: the members of a set of them in `\E`,
//! `\A`, a filter, a set map and `CHOOSE`, and variables that hold functions
//! on changing domains.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Status, Strategy};
use symbolic_golden::{Checked, number};

const CORPUS: &str = "symbolic-function-sets";
const MODELS: &[&str] = &[
    "Leaders",
    "Leaders/LeadersShared",
    "Inboxes",
    "Inboxes/InboxesOnce",
];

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
        r"\E f \in {g \in [s -> 0..1] : \A k \in s : g = [j \in s |-> g[k]]} : TRUE",
        // A filtered set as a value.
        r"Cardinality({g \in [s -> 0..1] : \A k \in s : g[k] = 1}) = 1",
        r"({g \in [s -> 0..1] : \A k \in s : g[k] = 2} = {}) <=> s # {}",
        r"{g \in [s -> 0..2] : \A k \in s : g[k] > n} = {g \in [s -> 1..2] : \A k \in DOMAIN g : g[k] > n}",
        r"[k \in s |-> n] \in {g \in [s -> 0..2] : \A k \in s : g[k] >= n}",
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

/// A variable whose function gains and loses keys, and one that holds such a
/// function in each entry.
fn changing(keys: &str, claim: &str) -> String {
    r"---- MODULE Model ----
EXTENDS Integers, TLC, FiniteSets
VARIABLES f, r
Keys == KEYS
Init == f = [k \in {} |-> 0] /\ r = [n \in {5, 6} |-> [k \in {} |-> 0]]
Add(k) == f' = (k :> Cardinality(DOMAIN f)) @@ f /\ UNCHANGED r
Cut(k) == k \in DOMAIN f /\ f' = [x \in DOMAIN f \ {k} |-> f[x]] /\ UNCHANGED r
Save == \E n \in {5, 6} : r' = [r EXCEPT ![n] = f] /\ UNCHANGED f
Next == Save \/ \E k \in Keys : Add(k) \/ Cut(k)
Inv == CLAIM
====
"
    .replace("KEYS", keys)
    .replace("CLAIM", claim)
}

#[test]
fn a_function_with_changing_keys_agrees_with_core() -> Checked {
    for keys in [
        r#"{"a", "b"}"#,
        "{3, 7}",
        "{<<1, 2>>, <<2, 1>>}",
        r"{[a |-> 1], [a |-> 2, b |-> 1]}",
        "{{}, {1}}",
    ] {
        for claim in [
            r"DOMAIN f \subseteq Keys /\ \A k \in DOMAIN f : f[k] \in 0..2",
            r"(f = r[5]) <=> (DOMAIN f = DOMAIN r[5] /\ \A k \in DOMAIN f : f[k] = r[5][k])",
            r"\A k \in Keys \ DOMAIN f : [f EXCEPT ![k] = 9] = f",
            r"\A k \in DOMAIN f : [f EXCEPT ![k] = @ + 1][k] = f[k] + 1",
            r"DOMAIN (f @@ r[6]) = DOMAIN f \cup DOMAIN r[6]",
            r"\A k \in DOMAIN f : (f @@ r[6])[k] = f[k]",
            r"(f = <<>>) <=> (DOMAIN f = {})",
            r"f \in [DOMAIN f -> 0..2]",
        ] {
            let (core, status, row) =
                symbolic_golden::inline("function-changing", &changing(keys, claim), CONFIG)?;
            assert_eq!(core["verdict"], "success", "{keys} {claim}: {core}");
            assert_eq!(status, Status::Success, "{keys} {claim}: {row:?}");
            for key in ["distinct", "generated"] {
                let counted = core["statistics"][key].as_u64();
                assert!(counted.is_some(), "{core}");
                assert_eq!(number(&row, key), counted, "{keys} {claim}");
            }
            let opposite = changing(keys, &format!("~({claim})"));
            let (core, status, row) =
                symbolic_golden::inline("function-changing", &opposite, CONFIG)?;
            assert_ne!(core["verdict"], "success", "{keys} {claim}: {core}");
            assert_eq!(status, Status::Violation, "{keys} {claim}: {row:?}");
        }
    }
    Ok(())
}

/// `Init` can give functions and records on different domains.
#[test]
fn initial_functions_on_different_domains_agree_with_core() -> Checked {
    let module = |claim: &str| {
        r#"---- MODULE Model ----
EXTENDS Integers, TLC, FiniteSets
VARIABLES f, x
Init == /\ f = ("a" :> 0) \/ f = ("b" :> 1) @@ ("c" :> 0) @@ ("d" :> 2)
        /\ x \in {[a |-> 1], [b |-> 2, c |-> 1]}
Next == \/ f' = x /\ UNCHANGED x
        \/ f' = [k \in DOMAIN f \ {"d"} |-> f[k]] /\ UNCHANGED x
Inv == CLAIM
====
"#
        .replace("CLAIM", claim)
    };
    for claim in [
        r#"DOMAIN f \in {{"a"}, {"b", "c"}, {"b", "c", "d"}}"#,
        r#"("d" \in DOMAIN f) <=> (Cardinality(DOMAIN f) = 3)"#,
        r#"("b" \in DOMAIN (x @@ ("z" :> 0))) <=> x # [a |-> 1]"#,
        r"DOMAIN (x @@ f) = DOMAIN x \cup DOMAIN f",
        r"\A k \in DOMAIN x : (x @@ f)[k] = x[k]",
        r"(f = x) <=> (DOMAIN f = DOMAIN x /\ \A k \in DOMAIN f : f[k] = x[k])",
    ] {
        for (claim, holds) in [(claim.to_owned(), true), (format!("~({claim})"), false)] {
            let source = module(&claim);
            let (core, status, row) = symbolic_golden::inline("function-initial", &source, CONFIG)?;
            assert_eq!(core["verdict"] == "success", holds, "{claim}: {core}");
            let expected = if holds {
                Status::Success
            } else {
                Status::Violation
            };
            assert_eq!(status, expected, "{claim}: {row:?}");
            if holds {
                for key in ["distinct", "generated"] {
                    let counted = core["statistics"][key].as_u64();
                    assert_eq!(number(&row, key), counted, "{claim}");
                }
            }
        }
    }
    Ok(())
}

/// An application outside the domain is an error where a state reaches it.
#[test]
fn a_changing_function_is_not_read_outside_its_domain() -> Checked {
    for (claim, fails) in [
        (r#"f["a"] \in 0..2"#, true),
        (r#""a" \in DOMAIN f => f["a"] \in 0..2"#, false),
        (r#"r[5]["b"] \in 0..2"#, true),
    ] {
        let source = changing(r#"{"a", "b"}"#, claim);
        let (core, status, row) = symbolic_golden::inline("function-outside", &source, CONFIG)?;
        assert_eq!(core["verdict"] == "success", !fails, "{claim}: {core}");
        assert_eq!(status == Status::Success, !fails, "{claim}: {row:?}");
    }
    Ok(())
}

/// A model whose one step changes `f` or `r`, with `Type` beside the claim.
fn stepping(defs: &str, init: &str, step: &str, claim: &str) -> String {
    format!(
        "---- MODULE Model ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\n\
         CONSTANTS m1, m2, A_a, A_b\nVARIABLES f, r, n\n{defs}\n\
         Init == n = 0 /\\ {init}\nNext == n < 3 /\\ n' = n + 1 /\\ {step}\n\
         Sym == Permutations({{m1, m2}})\nInv == {claim}\n====\n"
    )
}

const CONSTANTS: &str = "CONSTANTS m1 = m1 m2 = m2 A_a = A_a A_b = A_b\n";

/// A claim that holds in every state, and its opposite, with the counts of
/// Core.
fn claim_and_opposite(
    name: &str,
    model: impl Fn(&str) -> String,
    config: &str,
    claim: &str,
) -> Checked {
    for (claim, holds) in [(claim.to_owned(), true), (format!("~({claim})"), false)] {
        let source = model(&claim);
        let (core, status, row) = symbolic_golden::inline(name, &source, config)?;
        assert_eq!(core["verdict"] == "success", holds, "{source}: {core}");
        let expected = if holds {
            Status::Success
        } else {
            Status::Violation
        };
        assert_eq!(status, expected, "{source}: {row:?}");
        if holds {
            for key in ["distinct", "generated"] {
                let counted = core["statistics"][key].as_u64();
                assert_eq!(number(&row, key), counted, "{source}");
            }
        }
    }
    Ok(())
}

/// A key that the declared type has no place for is never read as absent.
#[test]
fn a_key_outside_the_declared_type_is_a_violation() -> Checked {
    let init = r#"f = ("a" :> 0) /\ r = [i \in {5, 6} |-> f]"#;
    for declared in [
        r#"DOMAIN f \subseteq {"a"}"#,
        r#"f \in [{"a"} -> 0..1]"#,
        r#"r \in [{5, 6} -> [{"a"} -> 0..1]] /\ DOMAIN f \subseteq {"a"}"#,
    ] {
        for step in [
            r#"f' = ("b" :> 1) @@ f /\ UNCHANGED r"#,
            r#"f' = [k \in DOMAIN f \cup {"b"} |-> 1] /\ UNCHANGED r"#,
            r#"\E m \in {[to |-> "a", v |-> 0], [to |-> "b", v |-> 1]} : f' = (m.to :> m.v) @@ f /\ UNCHANGED r"#,
        ] {
            let model = |claim: &str| stepping(&format!("Type == {declared}"), init, step, claim);
            let config = format!("{CONSTANTS}{CONFIG}INVARIANT Type\n");
            let (core, status, row) =
                symbolic_golden::inline("function-declared", &model("TRUE"), &config)?;
            assert_eq!(core["verdict"], "invariant-violation", "{step}: {core}");
            assert_eq!(status, Status::Violation, "{declared} {step}: {row:?}");
            // Without the type as an invariant the key is there.
            let config = format!("{CONSTANTS}{CONFIG}");
            let claim = r#"n = 0 \/ "b" \in DOMAIN f \/ f = ("a" :> 0)"#;
            claim_and_opposite("function-declared", model, &config, claim)?;
        }
    }
    let step = r#"r' = [r EXCEPT ![5] = ("b" :> 1) @@ @] /\ UNCHANGED f"#;
    let declared = r#"Type == r \in [{5, 6} -> [{"a"} -> 0..1]]"#;
    let config = format!("{CONSTANTS}{CONFIG}INVARIANT Type\n");
    let source = stepping(declared, init, step, "TRUE");
    let (core, status, row) = symbolic_golden::inline("function-declared", &source, &config)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(status, Status::Violation, "{row:?}");
    Ok(())
}

/// A key is the same however it is written.
#[test]
fn equal_keys_share_one_entry() -> Checked {
    let config = format!("{CONSTANTS}{CONFIG}");
    for (left, right, same) in [
        ("<<1, 2>>", r"[i \in 1..2 |-> i]", true),
        ("[a |-> 1]", r#"("a" :> 1)"#, true),
        ("[a |-> 1, b |-> 2]", r#"("b" :> 2) @@ ("a" :> 1)"#, true),
        ("[a |-> <<1>>]", r"[a |-> [i \in {1} |-> i]]", true),
        ("<<>>", r"[i \in {} |-> 1]", true),
        ("{1, 2}", "{2, 1, 1}", true),
        ("{<<1>>, <<2>>}", "{(1 :> 2), (1 :> 1)}", true),
        ("<<1, 2>>", "<<2, 1>>", false),
        ("[a |-> 1]", r#"("a" :> 2)"#, false),
    ] {
        let defs = format!("K1 == {left}\nK2 == {right}");
        let size = if same { 1 } else { 2 };
        let claim = format!("n > 0 => Cardinality(DOMAIN f) = {size} /\\ f[K2] = n");
        let step = r"f' = (K2 :> n + 1) @@ f /\ UNCHANGED r";
        let model = |claim: &str| stepping(&defs, r"f = (K1 :> 0) /\ r = 0", step, claim);
        claim_and_opposite("function-keys", model, &config, &claim)?;
    }
    Ok(())
}

/// A typed model value equals no value of another kind, and TLC stops on
/// the comparison; an untyped one differs from every other value.
#[test]
fn a_typed_model_value_is_no_key_beside_another_kind() -> Checked {
    let config = format!("{CONSTANTS}{CONFIG}");
    let step = r"f' = (K2 :> 1) @@ f /\ UNCHANGED r";
    let init = r"f = (K1 :> 0) /\ r = 0";
    for (left, right) in [("m1", "1"), ("m1", "m2"), ("m1", "<<1>>"), ("A_a", "A_b")] {
        let defs = format!("K1 == {left}\nK2 == {right}");
        let claim = r"n = 0 \/ (Cardinality(DOMAIN f) = 2 /\ f[K1] = 0 /\ f[K2] = 1)";
        let model = |claim: &str| stepping(&defs, init, step, claim);
        claim_and_opposite("function-typed", model, &config, claim)?;
    }
    for right in ["1", "\"s\"", "<<1>>"] {
        let defs = format!("K1 == A_a\nK2 == {right}");
        for claim in [
            "Cardinality(DOMAIN f) <= 2",
            "~(Cardinality(DOMAIN f) <= 2)",
        ] {
            let source = stepping(&defs, init, step, claim);
            let (_, status, row) = symbolic_golden::inline("function-typed", &source, &config)?;
            assert_eq!(status, Status::Unsupported, "{source}: {row:?}");
        }
    }
    Ok(())
}

/// TLC leaves the value of `EXCEPT` unread where the key is absent.
#[test]
fn except_at_an_absent_key_reads_no_value() -> Checked {
    let config = format!("{CONSTANTS}{CONFIG}");
    let init = r#"f = ("a" :> 0) /\ r = [i \in {5, 6} |-> f]"#;
    for value in [r"1 \div 0", r#"f["q"]"#, "Head(<<>>)", "@ + 1"] {
        for step in [
            format!(r#"f' = [f EXCEPT !["z"] = {value}] /\ UNCHANGED r"#),
            format!(r#"r' = [r EXCEPT ![5]["z"] = {value}] /\ UNCHANGED f"#),
            format!(r#"r' = [r EXCEPT ![9]["a"] = {value}] /\ UNCHANGED f"#),
            format!(
                r#"(IF n = 0 THEN f' = ("b" :> 2) @@ f ELSE f' = [f EXCEPT !["z"] = {value}]) /\ UNCHANGED r"#
            ),
        ] {
            let claim = r#""z" \notin DOMAIN f /\ "z" \notin DOMAIN r[5] /\ f["a"] = 0"#;
            let model = |claim: &str| stepping("", init, &step, claim);
            claim_and_opposite("function-except", model, &config, claim)?;
        }
    }
    // Where the key is there, the error stays.
    let step = r#"(IF n = 0 THEN f' = ("b" :> 2) @@ f ELSE f' = [f EXCEPT !["b"] = 1 \div 0]) /\ UNCHANGED r"#;
    let source = stepping("", init, step, "TRUE");
    let (core, status, row) = symbolic_golden::inline("function-except", &source, &config)?;
    assert_ne!(core["verdict"], "success", "{core}");
    assert_ne!(status, Status::Success, "{row:?}");
    Ok(())
}

/// A permutation moves the keys with the values. The counts are TLC's.
#[test]
fn symmetry_moves_the_keys() -> Checked {
    for (init, step, distinct, generated) in [
        (
            r"f = <<>> /\ r = 0",
            r"\E k \in {m1, m2} : f' = (k :> n) @@ f /\ UNCHANGED r",
            7,
            9,
        ),
        (
            r"f = <<>> /\ r = 0",
            r"\E k, j \in {m1, m2} : f' = (<<k, j>> :> 1) @@ f /\ UNCHANGED r",
            17,
            37,
        ),
        (
            r"f = <<>> /\ r = 0",
            r"\E k \in SUBSET {m1, m2} : f' = (k :> 1) @@ f /\ UNCHANGED r",
            21,
            45,
        ),
        (
            r"f = <<>> /\ r = 0",
            r"\E k \in {m1, m2} : f' = ([to |-> k] :> 1) @@ f /\ UNCHANGED r",
            6,
            9,
        ),
    ] {
        for (claim, holds) in [("n <= 3", true), ("n < 3", false)] {
            let source = stepping("", init, step, claim);
            let config = format!("{CONSTANTS}{CONFIG}SYMMETRY Sym\n");
            let (_, status, row) = symbolic_golden::inline("function-symmetry", &source, &config)?;
            if holds {
                assert_eq!(status, Status::Success, "{step}: {row:?}");
                assert_eq!(number(&row, "distinct"), Some(distinct), "{step}");
                assert_eq!(number(&row, "generated"), Some(generated), "{step}");
            } else {
                assert_eq!(status, Status::Violation, "{step}: {row:?}");
            }
        }
    }
    Ok(())
}

/// A step can store a record where every earlier value is a marker.
#[test]
fn a_record_takes_the_place_of_a_marker() -> Checked {
    let module = |claim: &str| {
        format!(
            "---- MODULE Model ----\nEXTENDS Integers\nCONSTANT None\nVARIABLES t, n\n\
             Init == t = [b \\in {{\"p\", \"q\"}} |-> [k \\in {{\"x\"}} |-> None]] /\\ n = 0\n\
             Made == [pid |-> n + 1, at |-> [epoch |-> n, parts |-> {{}}]]\n\
             Next == /\\ n < 2 /\\ n' = n + 1\n        /\\ \\E b \\in {{\"p\", \"q\"}} : \
             t' = [t EXCEPT ![b][\"x\"] = Made]\nInv == {claim}\n====\n"
        )
    };
    for claim in [
        r#"(n = 0) <=> (t["p"]["x"] = None /\ t["q"]["x"] = None)"#,
        r#"\A b \in {"p", "q"} : t[b]["x"] # None => t[b]["x"].at.epoch = t[b]["x"].pid - 1 /\ t[b]["x"].at.parts = {}"#,
    ] {
        for (claim, holds) in [(claim.to_owned(), true), (format!("~({claim})"), false)] {
            let source = module(&claim);
            let config = format!("CONSTANT None = None\n{CONFIG}");
            let (core, status, row) = symbolic_golden::inline("function-marker", &source, &config)?;
            assert_eq!(core["verdict"] == "success", holds, "{claim}: {core}");
            let expected = if holds {
                Status::Success
            } else {
                Status::Violation
            };
            assert_eq!(status, expected, "{claim}: {row:?}");
        }
    }
    Ok(())
}

/// `f`, in a record or not, whose value at `key` grows from `empty` to
/// `grown` in one trial, before the next one finds that the key can go.
fn grown_first(key: &str, (empty, grown): (&str, &str), field: &str, claim: &str) -> String {
    let whole = |map: &str| {
        if field == "f" {
            map.to_owned()
        } else {
            format!("[m |-> {map}, c |-> 0]")
        }
    };
    let (start, more, none) = (
        whole("(K :> Empty)"),
        whole("(K :> Grown)"),
        whole(r"[x \in {} |-> {}]"),
    );
    format!(
        "---- MODULE Model ----\nEXTENDS Integers, TLC\nVARIABLES f, g\n\
         K == {key}\nEmpty == {empty}\nGrown == {grown}\n\
         Init == f = {start} /\\ g = (K :> Empty)\n\
         A == {field} # g /\\ f' = {none} /\\ g' = g\n\
         B == f' = {more} /\\ g' = g\n\
         Next == A \\/ B\nInv == {claim}\n====\n"
    )
}

/// The values of a function grow in one trial, and the next one finds that
/// its keys change. Values that no optional entry can hold are refused.
#[test]
fn keys_change_after_the_values_have_grown() -> Checked {
    let name = "function-grown-first";
    for field in ["f", "f.m"] {
        let claim = format!(
            r"DOMAIN {field} = {{}} \/ {field} = g \/ (DOMAIN {field} = {{K}} /\ {field}[K] = Grown)"
        );
        for values in [
            ("{}", "{1}"),
            ("[s |-> {}, k |-> 0]", "[s |-> {1}, k |-> 2]"),
            (r#"[i \in {"x"} |-> {}]"#, r#"[i \in {"x"} |-> {1}]"#),
            ("<<>>", "<<1>>"),
            ("<<>>", "<<{1}>>"),
            ("0", "1"),
        ] {
            for key in ["<<1, 2>>", "5", "\"a\""] {
                let model = |claim: &str| grown_first(key, values, field, claim);
                claim_and_opposite(name, model, CONFIG, &claim)?;
                // The state without the key is reached.
                let source = model(&format!("DOMAIN {field} # {{}}"));
                let (core, status, row) = symbolic_golden::inline(name, &source, CONFIG)?;
                assert_eq!(core["verdict"], "invariant-violation", "{core}");
                assert_eq!(status, Status::Violation, "{source}: {row:?}");
            }
        }
        for values in [
            (r"[i \in {1, 2} |-> {}]", r"[i \in {1, 2} |-> {i}]"),
            (r"[i \in {5, 6} |-> {}]", r"[i \in {5, 6} |-> {i}]"),
        ] {
            let source = grown_first("5", values, field, &claim);
            let (_, status, row) = symbolic_golden::inline(name, &source, CONFIG)?;
            assert_eq!(status, Status::Unsupported, "{source}: {row:?}");
        }
    }
    Ok(())
}

/// `SetToBag` and `EmptyBag` give functions, which a step can store and
/// change.
#[test]
fn bags_are_functions_on_their_elements() -> Checked {
    let module = |claim: &str| {
        r#"---- MODULE Model ----
EXTENDS Integers, TLC, Bags
VARIABLES s, b
Mail == {[to |-> "a", n |-> 1], [to |-> "b", n |-> 1]}
Init == s \in SUBSET Mail /\ b = [i \in 1..2 |-> IF i = 1 THEN SetToBag(s) ELSE EmptyBag]
Put(i, m) == b' = [b EXCEPT ![i] = (m :> (IF m \in DOMAIN @ THEN @[m] + 1 ELSE 1)) @@ @]
Next == UNCHANGED s /\ \E i \in 1..2, m \in Mail : (m \in DOMAIN b[i] => b[i][m] < 2) /\ Put(i, m)
Inv == CLAIM
====
"#
        .replace("CLAIM", claim)
    };
    for claim in [
        r"s \subseteq DOMAIN b[1] /\ \A m \in DOMAIN b[1] : b[1][m] \in 1..2",
        r"DOMAIN SetToBag(s) = s /\ \A m \in s : SetToBag(s)[m] = 1",
        r"(SetToBag(s) = EmptyBag) <=> (s = {})",
        r"(b[2] = EmptyBag) <=> (DOMAIN b[2] = {})",
        r"s # {} => (CHOOSE m \in DOMAIN SetToBag(s) : TRUE).n = 1",
    ] {
        for (claim, holds) in [(claim.to_owned(), true), (format!("~({claim})"), false)] {
            let source = module(&claim);
            let (core, status, row) = symbolic_golden::inline("function-bags", &source, CONFIG)?;
            assert_eq!(core["verdict"] == "success", holds, "{claim}: {core}");
            let expected = if holds {
                Status::Success
            } else {
                Status::Violation
            };
            assert_eq!(status, expected, "{claim}: {row:?}");
            if holds {
                for key in ["distinct", "generated"] {
                    let counted = core["statistics"][key].as_u64();
                    assert_eq!(number(&row, key), counted, "{claim}");
                }
            }
        }
    }
    Ok(())
}

/// A tuple in a record field or an entry can grow from `<<>>`, and a
/// function with gaps is in `Seq(S)` only where its keys are `1..n`.
#[test]
fn a_sequence_inside_another_value_grows() -> Checked {
    let module = |claim: &str| {
        r"---- MODULE Model ----
EXTENDS Integers, Sequences, TLC
VARIABLES q, saved, sent, gaps
Init == q = <<>> /\ saved = [log |-> <<>>, n |-> 0] /\ sent = [i \in {4, 5} |-> <<>>] /\ gaps = <<>>
Add == \E v \in 1..2 : Len(q) < 3 /\ q' = Append(q, v) /\ UNCHANGED <<saved, sent, gaps>>
Save == saved' = [log |-> SubSeq(q, 1, Len(q) - 1), n |-> Len(q)] /\ UNCHANGED <<q, sent, gaps>>
Send == \E i \in {4, 5} : sent' = [sent EXCEPT ![i] = q] /\ UNCHANGED <<q, saved, gaps>>
Fill == \E k \in 1..2 : Len(q) = 1 /\ gaps' = (k :> q[1]) @@ gaps /\ UNCHANGED <<q, saved, sent>>
Next == Add \/ Save \/ Send \/ Fill
Inv == CLAIM
====
"
        .replace("CLAIM", claim)
    };
    for claim in [
        r"saved.log \in Seq(1..2) /\ (saved.n > 0 => Len(saved.log) = saved.n - 1)",
        r"\A i \in {4, 5} : sent[i] \in Seq(1..2) /\ Len(sent[i]) <= Len(q)",
        r"saved.log \o sent[4] \in Seq(1..2)",
        r"(2 \in DOMAIN gaps => 1 \in DOMAIN gaps) => gaps \in Seq(1..2)",
        r"(2 \in DOMAIN gaps => 1 \in DOMAIN gaps) => (gaps \in Seq(1..1) <=> \A k \in DOMAIN gaps : gaps[k] = 1)",
    ] {
        for (claim, holds) in [(claim.to_owned(), true), (format!("~({claim})"), false)] {
            let source = module(&claim);
            let (core, status, row) =
                symbolic_golden::inline("function-sequences", &source, CONFIG)?;
            assert_eq!(core["verdict"] == "success", holds, "{claim}: {core}");
            let expected = if holds {
                Status::Success
            } else {
                Status::Violation
            };
            assert_eq!(status, expected, "{claim}: {row:?}");
            if holds {
                for key in ["distinct", "generated"] {
                    let counted = core["statistics"][key].as_u64();
                    assert_eq!(number(&row, key), counted, "{claim}");
                }
            }
        }
    }
    // Where it has a gap, TLC cannot test it.
    let source = module(r"gaps \in Seq(1..2)");
    let (core, status, row) = symbolic_golden::inline("function-sequences", &source, CONFIG)?;
    assert_ne!(core["verdict"], "success", "{core}");
    assert_ne!(status, Status::Success, "{row:?}");
    Ok(())
}
