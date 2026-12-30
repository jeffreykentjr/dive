//! A union of a set that stays lazy, such as `[{"a", "b"} -> 1..3]`, and an
//! element of another kind. In the default profile Core finds the violation and
//! the independent validator lists the same union, although TLC's comparison
//! cannot order a function and a string. A claim that holds has exit 0.
//! `SetToSeq` and `CHOOSE` read a set in one order in both engines, also when
//! its members hold sets of open size, such as `{"a", TRUE}` (#2749).
//! `FoldFunction` reads a domain of several kinds in that order too. `""` and
//! `<<>>` are one value, so a set has one order whichever of them it holds.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Checks `Inv == x = 1 => claim`, with `x` going from 0 to 2.
fn check(name: &str, claim: &str, exit: i32) -> TestResult {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-lazy-union-kinds-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, SequencesExt, Functions\nCONSTANT C\nVARIABLE x\n\
             S == [{{\"a\", \"b\"}} -> 1..3]\nT == [{{\"a\", \"b\"}} -> 1..2]\n\
             R == [a : 1..3, b : 1..3]\n\
             O == {{<<{{\"b\", 10}}, 2>>, <<{{\"a\", TRUE}}, 9>>, <<{{}}, 1>>}}\n\
             P == {{<<<<{{\"a\", TRUE}}>>, 9>>, <<{{1}}, 2>>}}\n\
             Q == {{<<1, 2>>, <<\"a\", 3>>}}\n\
             F == FoldFunction(LAMBDA e, acc : acc * 10 + e, 0, [e \\in Q |-> e[2]])\n\
             Init == x = 0\nNext == x < 2 /\\ x' = x + 1\n\
             Inv == x = 1 => ({claim})\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT C = C\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--config", "M.cfg", "--output", "json"])
        .output()?;
    assert_eq!(output.status.code(), Some(exit), "{name}: {output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    let confirmed = report["counterexample"]["validation"].as_str();
    assert_eq!(
        confirmed,
        (exit != 0).then_some("valid"),
        "{name}: {report}"
    );
    Ok(())
}

#[test]
fn a_violation_that_lists_the_union_is_confirmed() -> TestResult {
    for (name, claim) in [
        ("string", r#"(S \cup {"a"}) \subseteq T"#),
        ("string-first", r#"({"a"} \cup S) \subseteq T"#),
        ("boolean", r"(S \cup {TRUE}) \subseteq T"),
        ("number", r"(S \cup {x}) \subseteq T"),
        ("set", r"(S \cup {{x}}) \subseteq T"),
        ("records", r#"(R \cup {"a"}) \subseteq T"#),
        ("quantifier", r#"\A e \in S \cup {"a"} : e \in T"#),
        ("powerset", r#"(S \cup {"a"}) \in SUBSET T"#),
        ("filter", r#"{e \in S \cup {"a"} : e \in S} \subseteq T"#),
        ("difference", r#"(S \cup {"a"}) \ T = {}"#),
        ("size", r#"Cardinality(S \cup {"a"}) = 9"#),
        (
            "every-reading",
            r"IsFiniteSet([Nat -> (({x, TRUE} \X {x}) \cup ({3} \X {x}))])",
        ),
    ] {
        check(name, claim, 12)?;
    }
    Ok(())
}

#[test]
fn the_claims_that_hold_pass() -> TestResult {
    for (name, claim) in [
        ("inclusion", r#"T \subseteq (S \cup {"a"})"#),
        ("size", r#"Cardinality(S \cup {"a"}) = 10"#),
        ("quantifier", r#"\E e \in S \cup {"a"} : e = "a""#),
    ] {
        check(name, claim, 0)?;
    }
    Ok(())
}

#[test]
fn members_of_open_size_have_one_order() -> TestResult {
    for (name, claim, exit) in [
        ("second", r#"SetToSeq(O)[2] = <<{"a", TRUE}, 9>>"#, 0),
        ("not-second", r#"SetToSeq(O)[2] # <<{"a", TRUE}, 9>>"#, 12),
        ("function-beside-set", r"SetToSeq(P)[1][2] = 9", 12),
        ("function-beside-set-length", r"Len(SetToSeq(P)) = 3", 12),
        ("choice", r"(CHOOSE e \in P : TRUE)[2] = 9", 12),
        ("no-choice", r"(CHOOSE e \in P : TRUE)[2] # 9", 0),
        ("fold", "F = 23", 0),
        ("no-fold", "F # 23", 12),
        ("domain", r"DOMAIN [e \in Q |-> e[2]] # Q", 12),
        (
            "without-a-model-value",
            r"(CHOOSE e \in P \ {<<C, 4>>} : TRUE)[2] # 9",
            0,
        ),
        (
            "without-a-model-value-violated",
            r"(CHOOSE e \in P \ {<<C, 4>>} : TRUE)[2] = 9",
            12,
        ),
    ] {
        check(name, claim, exit)?;
    }
    Ok(())
}

/// `{"", "a"} = {<<>>, "a"}`, so what reads their elements in order gives one
/// value. A violated negation shows that independent validation agrees.
#[test]
fn a_set_has_one_order_whichever_form_of_the_empty_sequence_it_holds() -> TestResult {
    let pairs = [
        (r#"{"", "a"}"#, r#"{<<>>, "a"}"#),
        (r#"{"", "b", "a"}"#, r#"{"b", "a", <<>>}"#),
        (r#"{<<"", 1>>, <<"a", 0>>}"#, r#"{<<"a", 0>>, <<<<>>, 1>>}"#),
        (r#"{<<"", 2>>, <<<<>>, 1>>}"#, r#"{<<<<>>, 2>>, <<"", 1>>}"#),
        (r#"{{"", "b"}, {"a", "b"}}"#, r#"{{"a", "b"}, {<<>>, "b"}}"#),
    ];
    for (i, (a, b)) in pairs.iter().enumerate() {
        for (reads, equal) in [
            (
                "choose",
                format!(r"(CHOOSE e \in {a} : TRUE) = (CHOOSE e \in {b} : TRUE)"),
            ),
            ("sequence", format!("SetToSeq({a}) = SetToSeq({b})")),
            (
                "subset",
                format!("SetToSeq(SUBSET {a}) = SetToSeq(SUBSET {b})"),
            ),
            (
                "fold",
                format!(
                    r"LET G(s) == FoldFunction(LAMBDA e, acc : <<e, acc>>, 0, [k \in s |-> k]) IN G({a}) = G({b})"
                ),
            ),
        ] {
            check(&format!("empty-{reads}-{i}"), &equal, 0)?;
            check(
                &format!("empty-not-{reads}-{i}"),
                &format!("~({equal})"),
                12,
            )?;
        }
    }
    Ok(())
}

/// `<<>>` stands among the strings of a set, and is still told from them:
/// `{"", <<>>, "a"}` has two elements.
#[test]
fn the_empty_sequence_among_strings_is_one_element_with_the_empty_string() -> TestResult {
    for (i, (claim, exit)) in [
        (r#"Cardinality({<<>>, "a", ""}) = 2"#, 0),
        (r#"Cardinality({<<>>, "a", ""}) # 2"#, 12),
        (r#"{"", "a", <<>>} = {<<>>, "a"}"#, 0),
        (r#"{"", "a", <<>>} # {"", "a"}"#, 12),
        (r#""" \in {<<>>, "a", "b"}"#, 0),
        (r#"<<>> \notin {"", "a", "b"}"#, 12),
        (r#""c" \in {"", <<>>, "a"}"#, 12),
        (r#"Cardinality({"", "a"} \cup {<<>>, "b"}) = 3"#, 0),
        (r#"{<<>>, "a"} \cap {"", "b"} # {""}"#, 12),
        (r#"{<<>>, "a"} \subseteq {"", "a"}"#, 0),
    ]
    .iter()
    .enumerate()
    {
        check(&format!("among-{i}"), claim, *exit)?;
    }
    Ok(())
}

/// An equality that TLA+ leaves open is the same one with `""` and with `<<>>`,
/// so both sides of these equations change together, and the search and
/// independent validation agree on them.
#[test]
fn an_open_equality_is_one_for_both_forms_of_the_empty_sequence() -> TestResult {
    for (i, (a, b)) in [
        (
            r#"("a" \in {{1}, {"", 1}})"#,
            r#"("a" \in {{<<>>, 1}, {1}})"#,
        ),
        (
            r#"({<<>>, <<1>>} \subseteq {"", {1}, 1})"#,
            r#"({<<1>>, ""} \subseteq {"", {1}, 1})"#,
        ),
        (r#"("" = 1)"#, "(<<>> = 1)"),
        // No set is its own member, so neither form is in these sets.
        (r#"("" \in {"B", {""}})"#, r#"("" \in {{<<>>}, "B"})"#),
        (r#"SetToSeq({"", {""}})"#, "SetToSeq({{<<>>}, <<>>})"),
        (r#"({"", 1} = {1})"#, "({<<>>, 1} = {1})"),
    ]
    .iter()
    .enumerate()
    {
        check(&format!("open-{i}"), &format!("{a} = {b}"), 0)?;
        check(&format!("open-not-{i}"), &format!("~({a} = {b})"), 12)?;
    }
    Ok(())
}
