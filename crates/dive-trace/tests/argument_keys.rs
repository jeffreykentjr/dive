//! Every place where the replay compares an argument with a key of a function,
//! with arguments of another kind (#2929, #2933), and functions of several
//! arguments under `ENABLED` (#2936, #2941).
//!
//! TLA+ does not say whether `1 = "a"` (D-062). A claim that holds whether or
//! not it does must not lose its counterexample to TLC's comparison, and no
//! trace may show it violated.
use dive_eval::Options;
use dive_model::Recipe;
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Reads the one-state trace `x = 0` as a violation of `claim`.
fn violates(claim: &str, tlc: bool) -> Result<Validation, Box<dyn std::error::Error>> {
    let source = format!(
        "---- MODULE Keys ----\nEXTENDS Integers, Sequences, FiniteSets, Bags, TLC\nVARIABLE x\n\
         Init == x = 0\nNext == x' = 1 - x\nInv == x = 0 => ({claim})\n====\n"
    );
    let analysis = dive_sema::analyze_source("Keys.tla", &source, &dive_sema::Options::default());
    if !analysis.accepted() {
        return Err(format!("{claim}: {:?}", analysis.diagnostics()).into());
    }
    let config = dive_config::parse("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
        .into_config()
        .ok_or("config")?;
    let ir = dive_ir::lower(&analysis)?;
    let options = if tlc { Options::tlc() } else { Options::dive() };
    let recipe = Recipe::new(Arc::new(ir), config, options, false);
    let doc =
        TraceDoc::behavior(vec![json!({ "x": 0 })])?.with_ending(Ending::Invariant("Inv".into()));
    Ok(Session::new(recipe, None).try_read(&doc)?.0.validation)
}

/// Two values that TLA+ may make equal.
const PAIRS: &[(&str, &str)] = &[
    ("1", "{}"),
    ("1", "\"a\""),
    ("TRUE", "1"),
    ("<<1>>", "{}"),
    ("{}", "1"),
    ("\"a\"", "1"),
    ("<<1, 2>>", "<<\"a\", 2>>"),
    ("{1}", "{\"a\"}"),
];

/// Claims that hold if `K = L`: each reads a function at `L` that has `K`, or
/// the reverse, or updates it there.
const IF_EQUAL: &[&str] = &[
    r"[[z \in {K} |-> 4] EXCEPT ![L] = 5][K] = 5",
    r"[[z \in {K} |-> 4] EXCEPT ![K] = 5][L] = 5",
    r"[[z \in {K, 9} |-> 4] EXCEPT ![L] = @ + 1][K] = 5",
    r"[[z \in {K} |-> [y \in {K} |-> 4]] EXCEPT ![L][L] = 5][K][K] = 5",
    r"[[z \in {K} |-> [y \in {K} |-> 4]] EXCEPT ![K][L] = 5][L][K] = 5",
    r"[(K :> 4) EXCEPT ![L] = 5][K] = 5",
    r"[SetToBag({K}) EXCEPT ![L] = 5][K] = 5",
    r"[((K :> 4) @@ (9 :> 5)) EXCEPT ![L] = 5][K] = 5",
    r"((K :> 4) @@ (9 :> 5))[L] = 4",
    r"((L :> 4) @@ (K :> 5))[K] = 4",
    r"(K :> 4)[L] = 4",
    r"SetToBag({K})[L] = 1",
    r"LET f[z \in {K}] == 4 IN f[L] = 4",
    r"LET f[z \in {K}] == 4 IN [f EXCEPT ![L] = 5][K] = 5",
    r"[y, z \in {K} |-> 4][L, K] = 4",
    r"[[y, z \in {K} |-> 4] EXCEPT ![L, K] = 5][K, K] = 5",
    r"[<<y, z>> \in {<<K, 1>>} |-> 4][<<L, 1>>] = 4",
    r"[z \in {K} |-> 4][L] = 4",
    r"[z \in {K} |-> 4] = [z \in {L} |-> 4]",
    r"(CHOOSE z \in {K, 9} : z = L) = L",
    r"[a |-> (K :> 4)].a[L] = 4",
    r"[[a |-> (K :> 4)] EXCEPT !.a[L] = 5].a[K] = 5",
    r"(IF K = L THEN (K :> 4) ELSE (L :> 4))[L] = 4",
];

/// Claims that hold whatever TLA+ says of `K = L`.
const ALWAYS: &[&str] = &[
    r"[[z \in {K} |-> 4] EXCEPT ![L] = 4][K] = 4",
    r"[[z \in {K, L} |-> 4] EXCEPT ![L] = 5][L] = 5",
    r"[[z \in {K, L} |-> 4] EXCEPT ![K] = 5, ![L] = 5][K] = 5",
    r"[SetToBag({K, L}) EXCEPT ![L] = 5][L] = 5",
    r"[[e \in {[k |-> K, m |-> 1], [k |-> L, m |-> 2]} |-> 1] EXCEPT ![<<9, 9, 9, 9, 9>>] = 5] = [e \in {[k |-> K, m |-> 1], [k |-> L, m |-> 2]} |-> 1]",
    r"[SetToBag({K, L}) EXCEPT ![L] = 5] = [e \in {K, L} |-> IF e = L THEN 5 ELSE 1]",
];

#[test]
fn a_key_of_another_kind_refutes_no_violation_and_shows_none() -> TestResult {
    let mut wrong = Vec::new();
    let mut confirmed = 0;
    for (k, l) in PAIRS {
        let write = |claim: &str| -> String {
            claim
                .split_inclusive(|c: char| !c.is_alphanumeric())
                .map(|part| {
                    let name = part.trim_end_matches(|c: char| !c.is_alphanumeric());
                    let rest = &part[name.len()..];
                    match name {
                        "K" => format!("{k}{rest}"),
                        "L" => format!("{l}{rest}"),
                        _ => part.to_owned(),
                    }
                })
                .collect()
        };
        let claims = IF_EQUAL
            .iter()
            .map(|claim| write(&format!("(K = L) => ({claim})")))
            .chain(ALWAYS.iter().map(|claim| write(&format!("({claim})"))));
        for claim in claims {
            let holds = violates(&claim, false)?;
            if holds == Validation::Valid {
                wrong.push(format!("{claim} is shown violated"));
            }
            let fails = violates(&format!("~({claim})"), false)?;
            // A failure that names an open comparison does not say that the
            // claim holds.
            if matches!(&fails, Validation::Invalid(f) if !f.detail.contains("unspecified-value")) {
                wrong.push(format!("~({claim}) is refuted: {fails:?}"));
            }
            confirmed += u32::from(fails == Validation::Valid);
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(confirmed > 150, "only {confirmed} claims are confirmed");
    Ok(())
}

/// An `EXCEPT` of a computed function at a key that may be one of its keys,
/// where the value is the same in every reading (#3020). The comparison with
/// the key is the first one that is open.
#[test]
fn an_update_that_no_reading_sees_is_confirmed() -> TestResult {
    let mut claims = Vec::new();
    for (k, l) in [
        (r#""a""#, "1"),
        ("{}", "1"),
        ("TRUE", "1"),
        (r#"<<"a", 2>>"#, "<<2, \"a\">>"),
        (r#"{"a"}"#, "{1}"),
    ] {
        for function in [
            format!("({k} :> 4)"),
            format!("SetToBag({{{k}}})"),
            format!("(({k} :> 4) @@ ({k} :> 5))"),
        ] {
            claims.extend([
                format!("[{function} EXCEPT ![{l}] = 5][{k}] > 0"),
                format!("[{function} EXCEPT ![{l}] = @ + 1][{k}] > 0"),
                format!("[{function} EXCEPT ![{l}] = {function}[{k}]] = {function}"),
                format!(r"{k} \in DOMAIN [{function} EXCEPT ![{l}] = 5]"),
                format!("[{function} EXCEPT ![{l}] = 5, ![{k}] = 7][{k}] = 7"),
            ]);
        }
    }
    for l in ["1", "{}", "TRUE", "<<1>>"] {
        claims.extend([
            format!("[[a |-> 4] EXCEPT ![{l}] = 4].a = 4"),
            format!("[[a |-> 4, b |-> 6] EXCEPT ![{l}] = 5].b > 1"),
            format!("[[a |-> [b |-> 4]] EXCEPT !.a[{l}] = 5].a.b > 1"),
        ]);
    }
    let mut wrong = Vec::new();
    for claim in claims {
        let fails = violates(&format!("~({claim})"), false)?;
        // A function joined from two that share a key may be undecided.
        let joined = claim.contains("@@") && matches!(fails, Validation::Unsupported(_));
        if fails != Validation::Valid && !joined {
            wrong.push(format!("~({claim}): {fails:?}"));
        }
        let holds = violates(&claim, false)?;
        if !matches!(holds, Validation::Invalid(_)) && !joined {
            wrong.push(format!("{claim}: {holds:?}"));
        }
        if holds == Validation::Valid {
            wrong.push(format!("{claim} is shown violated"));
        }
        // TLC stops at the comparison.
        for claim in [claim.clone(), format!("~({claim})")] {
            let tlc = violates(&claim, true)?;
            if tlc == Validation::Valid {
                wrong.push(format!("{claim}: valid with TLC's comparisons"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// Without the premise the result depends on the comparison: nothing is
/// confirmed, neither the claim nor its opposite.
#[test]
fn an_answer_that_depends_on_the_comparison_is_not_confirmed() -> TestResult {
    for claim in [
        r#"[[z \in {1, 9} |-> 4] EXCEPT !["a"] = 5][1] = 5"#,
        r#"[[z \in {1} |-> [y \in {1} |-> 4]] EXCEPT !["a"][1] = 5][1][1] = 5"#,
        r#"[(1 :> 4) EXCEPT !["a"] = 5][1] = 5"#,
        r#"LET f[z \in {1}] == 4 IN [f EXCEPT !["a"] = 5][1] = 5"#,
        r#"[SetToBag({1, "a"}) EXCEPT !["a"] = 5][1] = 5"#,
        r#"[("a" :> 4) EXCEPT ![1] = 5]["a"] = 5"#,
        r#"[("a" :> 4) EXCEPT ![1] = 5]["a"] = 4"#,
        r#"[SetToBag({"a"}) EXCEPT ![1] = 5]["a"] = 5"#,
        "[[a |-> 4] EXCEPT ![1] = 5].a = 5",
        r#"("a" :> 4)[1] = 4"#,
        "[a |-> 4][1] = 4",
    ] {
        for tlc in [false, true] {
            for claim in [claim.to_owned(), format!("~({claim})")] {
                let read = violates(&claim, tlc)?;
                assert_ne!(read, Validation::Valid, "{claim}, tlc {tlc}");
            }
        }
    }
    Ok(())
}

/// A function read where TLA+ does not say whether it has a value: the
/// replay names the open comparison and does not refute the violation with
/// TLC's error.
#[test]
fn a_read_at_an_open_key_names_the_open_comparison() -> TestResult {
    for function in [r#"("a" :> 4)"#, r#"SetToBag({"a"})"#, "[a |-> 4]"] {
        for key in ["1", "{}", "TRUE", "<<1>>"] {
            let claim = format!("({function}[{key}] = 4) => x = 0");
            for claim in [claim.clone(), format!("~({claim})")] {
                let read = violates(&claim, false)?;
                let open = match &read {
                    Validation::Unsupported(why) => why.contains("unspecified"),
                    Validation::Invalid(failure) => failure.detail.contains("unspecified"),
                    _ => false,
                };
                assert!(open, "{claim}: {read:?}");
            }
        }
    }
    Ok(())
}

/// An action read from an updated function under `ENABLED`: the argument
/// differs from the updated key whatever TLA+ says of `1 = "a"`.
#[test]
fn an_action_at_a_key_that_certainly_differs_is_enabled() -> TestResult {
    let keys = r#"{<<1, 2>>, <<"a", 3>>}"#;
    for (updated, read, enabled) in [
        ("<<1, 2>>", r#"<<"a", 3>>"#, true),
        (r#"<<"a", 3>>"#, r#"<<"a", 3>>"#, false),
        (r#"<<"a", 3>>"#, "<<1, 2>>", true),
    ] {
        let action = format!(
            r"x' \in 0..1 /\ [[z \in {keys} |-> x' = 1 - x] EXCEPT ![{updated}] = x' = 5][{read}]"
        );
        let (yes, no) = if enabled { ("~", "") } else { ("", "~") };
        let shown = violates(&format!("{yes}ENABLED ({action})"), false)?;
        assert_eq!(shown, Validation::Valid, "{action}");
        let refuted = violates(&format!("{no}ENABLED ({action})"), false)?;
        assert!(
            matches!(refuted, Validation::Invalid(_)),
            "{action}: {refuted:?}"
        );
    }
    Ok(())
}

#[test]
fn names_that_share_a_bound_are_tested_one_by_one() -> TestResult {
    let step = r"/\ x' = 1 - x";
    let updated = r"[[i, j \in 1..2 |-> x' = (i * j) % 3] EXCEPT ![1, 2] = x' = 2]";
    for tlc in [false, true] {
        for (action, enabled) in [
            (format!(r"[j, k \in {{0}} |-> k = 0][0, 0] {step}"), true),
            (format!(r"[j, k \in {{0}} |-> k = 1][0, 0] {step}"), false),
            (format!(r"[j, k \in 0..1 |-> k = j + 1][0, 1] {step}"), true),
            (
                format!(r"[j, k \in 0..1 |-> k = j + 1][1, 0] {step}"),
                false,
            ),
            (
                format!(r"[i \in {{5}}, j, k \in 0..1 |-> k = i - 4][5, 0, 1] {step}"),
                true,
            ),
            (format!(r"{updated}[1, 1] /\ x' \in 0..1"), true),
            (format!(r"{updated}[1, 2] /\ x' \in 0..1"), false),
        ] {
            let (yes, no) = if enabled { ("~", "") } else { ("", "~") };
            let context = format!("{action}, tlc {tlc}");
            // TLC stops at an updated function whose values are actions.
            if tlc && action.contains("EXCEPT") {
                for not in [yes, no] {
                    let read = violates(&format!("{not}ENABLED ({action})"), tlc)?;
                    assert_ne!(read, Validation::Valid, "{context}");
                }
                continue;
            }
            let read = violates(&format!("{yes}ENABLED ({action})"), tlc)?;
            assert_eq!(read, Validation::Valid, "{context}");
            let read = violates(&format!("{no}ENABLED ({action})"), tlc)?;
            assert!(
                matches!(read, Validation::Invalid(_)),
                "{context}: {read:?}"
            );
        }
        // An argument outside the bound, or one too many.
        for action in [
            r"[j, k \in {0} |-> k = 0][0, 1]",
            r"[j, k \in {0} |-> k = 0][<<0, 0, 0>>]",
            r"[j, k \in {0} |-> k = 0][0]",
        ] {
            for not in ["", "~"] {
                let read = violates(&format!("{not}ENABLED ({action} {step})"), tlc)?;
                assert_ne!(read, Validation::Valid, "{action}, tlc {tlc}");
            }
        }
    }
    Ok(())
}
