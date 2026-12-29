//! Replay decides `IsFiniteSet` without comparing the elements of a literal
//! such as `{0, TRUE}`, whose equality TLA+ leaves open (#2494).
use dive_eval::Options;
use dive_model::Recipe;
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Replays `x = 0`, `x = 1` as a violation of `Inv`.
fn replay(invariant: &str) -> Result<Validation, Box<dyn std::error::Error>> {
    replay_with(invariant, Options::dive())
}

fn replay_with(
    invariant: &str,
    options: Options,
) -> Result<Validation, Box<dyn std::error::Error>> {
    let source = format!(
        r"---- MODULE Open ----
EXTENDS Integers, FiniteSets
VARIABLE x
s == {{x, TRUE}}
U == ({{1}} \X {{1}}) \cup ({{TRUE}} \X {{1}})
F == {{e \in {{1, 2}} \X {{1}} : e[1] # TRUE}}
Init == x = 0
Next == x' = 1 - x
Inv == ({invariant}) => x = 0
====
"
    );
    let analysis = dive_sema::analyze_source("Open.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let config = dive_config::parse("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .into_config()
        .ok_or("config")?;
    let recipe = Recipe::new(Arc::new(dive_ir::lower(&analysis)?), config, options, true);
    let doc = TraceDoc::behavior(vec![json!({"x": 0}), json!({"x": 1})])?
        .with_ending(Ending::Invariant("Inv".into()));
    Ok(Session::new(recipe, None).try_read(&doc)?.0.validation)
}

#[test]
fn finiteness_is_decided_and_its_negation_rejected() -> TestResult {
    for (set, finite) in [
        (r"s \X {x}", true),
        (r"{x} \X s", true),
        (r"[s -> {x}]", true),
        (r"[a : s, b : {x}]", true),
        (r"SUBSET s", true),
        (r"(s \X {}) \cup {x}", true),
        (r"(s \X {x}) \cup (s \X {2})", true),
        (r"((s \X {}) \cup {}) \X Nat", true),
        (r"(s \X {}) \ {x}", true),
        (r"((s \X {}) \ {x}) \X Nat", true),
        (r"(s \X {}) \cap Nat", true),
        (r"s \X Nat", false),
        (r"Nat \X s", false),
        (r"[a : s, b : Nat]", false),
        (r"(s \X Nat) \cup {x}", false),
        (r"(s \X {x}) \cup (Nat \X {x})", false),
    ] {
        let (yes, no) = (
            format!("IsFiniteSet({set})"),
            format!("~IsFiniteSet({set})"),
        );
        let (violated, held) = if finite { (yes, no) } else { (no, yes) };
        assert_eq!(replay(&violated)?, Validation::Valid, "{violated}");
        let read = replay(&held)?;
        assert!(matches!(read, Validation::Invalid(_)), "{held}: {read:?}");
    }
    Ok(())
}

/// `<<1, 1>>` and `<<3, 1>>` differ whatever `1 = TRUE` is, so this union has
/// two elements at least under every reading, and is listed under each.
#[test]
fn a_union_that_every_reading_lists_is_decided() -> TestResult {
    let union = r"((s \X {x}) \cup ({3} \X {x}))";
    for infinite in [
        format!(r"({union} \cap {union}) \X Nat"),
        format!(r"[Nat -> {union}]"),
        format!(r"[Nat -> ({union} \X {{x}})]"),
    ] {
        assert_eq!(
            replay(&format!("~IsFiniteSet({infinite})"))?,
            Validation::Valid,
            "{infinite}"
        );
        let read = replay(&format!("IsFiniteSet({infinite})"))?;
        assert!(
            matches!(read, Validation::Invalid(_)),
            "{infinite}: {read:?}"
        );
    }
    Ok(())
}

/// The constants `U` and `F` keep a lazy set for every reading of `1 = TRUE`,
/// and have one element more where it is FALSE. No size is confirmed.
#[test]
fn a_size_that_depends_on_the_reading_is_never_confirmed() -> TestResult {
    for set in ["U", "F"] {
        for size in 1..=2 {
            for claim in [
                format!("Cardinality({set}) = {size}"),
                format!("Cardinality({set}) # {size}"),
            ] {
                let read = replay(&claim)?;
                assert_ne!(read, Validation::Valid, "{claim}");
            }
        }
    }
    Ok(())
}

/// A choice from a lazy set lists it while a reading of `0 = {1}` is assumed.
#[test]
fn a_choice_from_a_lazy_set_under_a_reading_is_no_panic() -> TestResult {
    let (f, g) = (r"{e \in {0} : e = {1}}", "[1..2 -> 1..2]");
    for op in ["=", "#"] {
        let claim = format!(
            r"(CHOOSE e \in ({f} \cup {g}) : TRUE) {op} (CHOOSE e \in ({g} \cup {f}) : TRUE)"
        );
        let read = replay(&claim)?;
        assert!(
            matches!(
                read,
                Validation::Valid | Validation::Invalid(_) | Validation::Unsupported(_)
            ),
            "{claim}: {read:?}"
        );
    }
    Ok(())
}

/// Whether these sets are empty takes a comparison of their elements. Its
/// error says nothing about the trace.
#[test]
fn an_undecided_operand_is_a_refusal() -> TestResult {
    let union = r"((s \X {x}) \cup ({3} \X {x}))";
    for (claim, options) in [
        (
            r"~IsFiniteSet({e \in Nat : e > x})".to_owned(),
            Options::dive(),
        ),
        (
            format!(r"~IsFiniteSet(({union} \cap {union}) \X Nat)"),
            Options::tlc(),
        ),
        (format!(r"IsFiniteSet([Nat -> {union}])"), Options::tlc()),
        (
            format!(r"~IsFiniteSet([Nat -> ({union} \X {{x}})])"),
            Options::tlc(),
        ),
    ] {
        let read = replay_with(&claim, options)?;
        assert!(
            matches!(read, Validation::Unsupported(_)),
            "{claim}: {read:?}"
        );
    }
    Ok(())
}

/// `{} \X s` is empty whatever `s` is, so its functions to `Nat` are one. TLC
/// reports each claim as a violation. The replay confirms the first two and
/// may refuse the others, where a lazy set is an element or is held by one
/// (#2580); it contradicts none.
#[test]
fn an_empty_axis_beside_an_open_one_is_decided() -> TestResult {
    let functions = r"[({} \X s) -> Nat]";
    for (claim, decided) in [
        (
            format!(r"~IsFiniteSet([Nat -> SUBSET ({functions} \cap {functions})])"),
            true,
        ),
        (
            format!(r"~IsFiniteSet(({functions} \cap {functions}) \X Nat)"),
            true,
        ),
        (
            format!(r"IsFiniteSet(({functions} \ {functions}) \X Nat)"),
            false,
        ),
        (
            format!(r"IsFiniteSet([Nat -> {{{functions} \cap {functions}, {functions}}}])"),
            false,
        ),
        (
            format!(
                r"IsFiniteSet([Nat -> {{<<1, {functions} \cap {functions}>>, <<1, {functions}>>}}])"
            ),
            false,
        ),
    ] {
        let read = replay_with(&claim, Options::tlc())?;
        assert!(!matches!(read, Validation::Invalid(_)), "{claim}: {read:?}");
        assert!(!decided || read == Validation::Valid, "{claim}: {read:?}");
    }
    Ok(())
}

/// The elements of a lazy set matter only where the check needs them, so an
/// error in computing them does not refute a trace (#2580). TLC reports each
/// claim over `F` as a violation. Over `[Nat -> Nat]` it reports the first
/// five, and stops with an error on the last three.
#[test]
fn an_error_in_the_elements_of_a_lazy_set_is_a_refusal() -> TestResult {
    let functions = r"[({} \X s) -> Nat]";
    let infinite = "[Nat -> Nat]";
    for set in [functions, infinite] {
        let lazy = format!(r"{set} \cap {set}");
        for claim in [
            format!("IsFiniteSet({{{lazy}, {set}}})"),
            format!("IsFiniteSet({{<<1, {lazy}>>, <<1, {set}>>}})"),
            format!("IsFiniteSet({{[a |-> {lazy}], [a |-> {set}]}})"),
            format!("IsFiniteSet({{{{{lazy}}}, {{{set}}}}})"),
            format!(r"IsFiniteSet({{[q \in {{{lazy}}} |-> 1], [q \in {{{set}}} |-> 1]}})"),
            format!(r"IsFiniteSet([Nat -> {{[q \in {{{lazy}}} |-> 1], [q \in {{{set}}} |-> 1]}}])"),
            format!(r"IsFiniteSet({{{lazy}}} \cap {{{lazy}}})"),
            format!(r"IsFiniteSet({{{lazy}}} \ {{{lazy}}})"),
        ] {
            for options in [Options::dive(), Options::tlc()] {
                let read = replay_with(&claim, options)?;
                assert!(!matches!(read, Validation::Invalid(_)), "{claim}: {read:?}");
            }
        }
    }
    Ok(())
}

/// A comparison error between elements that are not lazy stays one, and so
/// does an error in the elements a quantifier ranges over.
#[test]
fn elements_that_are_not_lazy_keep_their_error() -> TestResult {
    for claim in [
        r#"IsFiniteSet([Nat -> {1, "a"}])"#,
        r"\A f \in [Nat -> Nat] \cap [Nat -> Nat] : TRUE",
        r"\A y \in {z \in {0, 1} : 1 \div z = 1} : TRUE",
    ] {
        let read = replay_with(claim, Options::tlc())?;
        assert!(matches!(read, Validation::Invalid(_)), "{claim}: {read:?}");
    }
    Ok(())
}
