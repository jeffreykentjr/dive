//! A record keeps a function field uncomputed, so a step that selects another
//! field replays even where computing the stored function fails.
use dive_eval::Options;
use dive_model::Recipe;
use dive_trace::{Check, Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// `x` counts from 0 while `guard` holds.
fn session(guard: &str, tlc: bool) -> Result<Session, Box<dyn std::error::Error>> {
    let source = format!(
        r"---- MODULE Stored ----
EXTENDS Naturals
VARIABLE x
F == [i \in 0..3 |-> i < 2]
R == [f |-> [i \in 0..3 |-> i < 2], g |-> [k \in {{1}} |-> 1 \div x]]
Init == x = 0
Next == {guard} /\ x' = x + 1
Bad == x # 2
====
"
    );
    let analysis = dive_sema::analyze_source("Stored.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let config = dive_config::parse("INIT Init\nNEXT Next\nINVARIANT Bad\n")
        .into_config()
        .ok_or("config")?;
    let options = if tlc { Options::tlc() } else { Options::dive() };
    let recipe = Recipe::new(Arc::new(dive_ir::lower(&analysis)?), config, options, true);
    Ok(Session::new(recipe, None))
}

fn read(session: &Session, word: &[i64]) -> Result<Validation, Box<dyn std::error::Error>> {
    let doc = TraceDoc::behavior(word.iter().map(|x| json!({"x": x})).collect())?
        .with_ending(Ending::Invariant("Bad".into()));
    Ok(session.try_read(&doc)?.0.validation)
}

/// Pinned TLC reports `Bad` at depth 3 for each guard.
#[test]
fn a_selected_function_replays_beside_one_that_cannot_be_computed() -> TestResult {
    const F: &str = r"[i \in 0..3 |-> i < 2]";
    const G: &str = r"[k \in {1} |-> 1 \div 0]";
    for tlc in [false, true] {
        for guard in [
            format!("[f |-> {F}, g |-> {G}].f[x]"),
            format!("[g |-> {G}, f |-> {F}].f[x]"),
            format!("[a |-> [f |-> {F}, g |-> {G}]].a.f[x]"),
            format!("[a |-> [g |-> {G}], f |-> {F}].f[x]"),
            format!("[a |-> <<{G}>>, f |-> {F}].f[x]"),
            format!("(LET r == [f |-> {F}, g |-> {G}] IN r.f[x])"),
            r"[f |-> [i \in 0..3 |-> IF i < 2 THEN TRUE ELSE 1 \div 0 = 0]].f[x]".to_owned(),
            "R.f[x]".to_owned(),
        ] {
            let model = session(&guard, tlc)?;
            assert_eq!(
                read(&model, &[0, 1, 2])?,
                Validation::Valid,
                "{guard}/{tlc}"
            );
            // A skipped state, a step without a change and a late first state.
            for (word, check) in [
                (&[0, 2][..], Check::Next),
                (&[0, 0, 2], Check::Next),
                (&[1, 2], Check::Init),
            ] {
                assert!(
                    matches!(read(&model, word)?, Validation::Invalid(ref failure)
                        if failure.check == check),
                    "{guard}/{word:?}/{tlc}"
                );
            }
            assert!(
                matches!(read(&model, &[0, 1])?, Validation::Invalid(_)),
                "{guard}/{tlc}"
            );
        }
    }
    Ok(())
}

/// The guard is false at 2, so no word goes on to 3.
#[test]
fn a_false_entry_of_the_selected_function_still_ends_the_word() -> TestResult {
    let guard = r"[f |-> F, g |-> [k \in {1} |-> 1 \div 0]].f[x + 1]";
    for tlc in [false, true] {
        assert!(matches!(
            read(&session(guard, tlc)?, &[0, 1, 2])?,
            Validation::Invalid(ref failure) if failure.check == Check::Next
        ));
    }
    Ok(())
}

/// Pinned TLC stops with an evaluation error in each: the record evaluates
/// its other fields and the domains of its functions, an application computes
/// the entry it reads, and only an applied field leaves functions uncomputed.
#[test]
fn errors_the_record_or_the_selection_raises_are_kept() -> TestResult {
    for tlc in [false, true] {
        for guard in [
            r"[f |-> F, g |-> 1 \div 0].f[x]",
            r"[f |-> F, g |-> [k \in 1..(1 \div 0) |-> 1]].f[x]",
            r"[f |-> F, a |-> [h |-> 1 \div 0, g |-> [k \in {1} |-> 1 \div 0]]].f[x]",
            r"[f |-> F, g |-> [k \in {1} |-> 1 \div 0]].g[1] = 1",
            r"[f |-> F, g |-> [k \in {1} |-> 1 \div 0]].g = F",
            r"[g |-> [k \in {1} |-> 1 \div 0], h |-> x].h < 2",
        ] {
            let validation = read(&session(guard, tlc)?, &[0, 1, 2])?;
            assert_ne!(validation, Validation::Valid, "{guard}/{tlc}");
        }
    }
    Ok(())
}
