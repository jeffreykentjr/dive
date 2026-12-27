//! Temporal replay through a `RECURSIVE` action: the word is checked on its
//! own steps, and a wrong word is still rejected.
use dive_eval::Options;
use dive_model::Recipe;
use dive_trace::{Check, Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// `Next == A(2)`, which adds 1 modulo 3; `definitions` gives `A` and the
/// properties.
const COUNT: &str = r"RECURSIVE A(_)
A(k) == IF k = 0 THEN x' = (x + 1) % 3 ELSE A(k - 1)
";

fn session(definitions: &str, property: &str, tlc: bool) -> Result<Session, String> {
    let source = format!(
        "---- MODULE Step ----\nEXTENDS Integers, TLC\nVARIABLE x\n{definitions}\
         Init == x = 0\nNext == A(2)\nProp == {property}\n====\n"
    );
    let analysis = dive_sema::analyze_source("Step.tla", &source, &dive_sema::Options::default());
    if !analysis.accepted() {
        return Err(format!("{:?}", analysis.diagnostics()));
    }
    let config = dive_config::parse("INIT Init\nNEXT Next\nPROPERTY Prop\n")
        .into_config()
        .ok_or("config")?;
    let ir = dive_ir::lower(&analysis).map_err(|e| e.to_string())?;
    let options = if tlc { Options::tlc() } else { Options::dive() };
    let recipe = Recipe::new(Arc::new(ir), config, options, true);
    Ok(Session::new(recipe, None))
}

fn read(
    session: &Session,
    word: &[i64],
    ending: Ending,
) -> Result<Validation, Box<dyn std::error::Error>> {
    let mut doc =
        TraceDoc::behavior(word.iter().map(|x| json!({ "x": x })).collect())?.with_ending(ending);
    doc.properties = vec!["Prop".into()];
    Ok(session.try_read(&doc)?.0.validation)
}

#[test]
fn a_violated_property_replays_and_a_wrong_word_is_rejected() -> TestResult {
    for tlc in [false, true] {
        let model = session(COUNT, "<>(x = 7)", tlc)?;
        let good = read(&model, &[0, 1, 2], Ending::Lasso { back_to: 0 })?;
        assert_eq!(good, Validation::Valid, "{tlc}");
        // A closing step, a middle step and a first state that `A` forbids.
        for (word, back_to, check) in [
            (&[0, 1, 2][..], 1, Check::Next),
            (&[0, 1], 0, Check::Next),
            (&[0, 2], 0, Check::Next),
            (&[1, 2, 0], 0, Check::Init),
        ] {
            let read = read(&model, word, Ending::Lasso { back_to })?;
            assert!(
                matches!(read, Validation::Invalid(ref failure) if failure.check == check),
                "{word:?} to {back_to}, {tlc}: {read:?}"
            );
        }
        // The word is a behavior, and the property holds on it.
        let holds = session(COUNT, "<>(x = 2)", tlc)?;
        let read = read(&holds, &[0, 1, 2], Ending::Lasso { back_to: 0 })?;
        assert!(matches!(read, Validation::Invalid(_)), "{tlc}: {read:?}");
    }
    Ok(())
}

/// The recursive call may be an atom of the property itself. The loop takes
/// `A` at every position.
#[test]
fn a_property_that_names_the_action_is_evaluated_on_each_step() -> TestResult {
    for tlc in [false, true] {
        for (property, violated) in [
            ("[]<><<A(1)>>_x", false),
            ("<>[][A(1)]_x", false),
            ("WF_x(A(1))", false),
            ("[]<>(ENABLED A(1))", false),
            ("~[]<><<A(1)>>_x", true),
            ("[]<><<A(1) /\\ x' = x>>_x", true),
            ("<>[][A(1) /\\ x' = 1]_x", true),
            ("<>~(ENABLED A(1))", true),
        ] {
            let model = session(COUNT, property, tlc)?;
            let read = read(&model, &[0, 1, 2], Ending::Lasso { back_to: 0 })?;
            if violated {
                assert_eq!(read, Validation::Valid, "{property}, {tlc}");
            } else {
                assert!(
                    matches!(read, Validation::Invalid(_)),
                    "{property}, {tlc}: {read:?}"
                );
            }
        }
    }
    Ok(())
}

/// An operator the recursive action is given is checked where it is passed.
#[test]
fn an_operator_argument_is_followed() -> TestResult {
    const PASSED: &str = r"Set(v) == x' = v
Loud(v) == PrintT(v) /\ x' = v
RECURSIVE B(_, _)
B(Op(_), k) == IF k = 0 THEN Op((x + 1) % 3) ELSE B(Op, k - 1)
";
    let lasso = Ending::Lasso { back_to: 0 };
    let quiet = format!("{PASSED}A(k) == B(Set, k)\n");
    let model = session(&quiet, "<>(x = 7)", false)?;
    assert_eq!(read(&model, &[0, 1, 2], lasso.clone())?, Validation::Valid);
    let wrong = read(&model, &[0, 1], lasso.clone())?;
    assert!(
        matches!(wrong, Validation::Invalid(ref failure) if failure.check == Check::Next),
        "{wrong:?}"
    );
    let loud = format!("{PASSED}A(k) == B(Loud, k)\n");
    let read = read(&session(&loud, "<>(x = 7)", false)?, &[0, 1, 2], lasso)?;
    assert!(matches!(read, Validation::Unsupported(_)), "{read:?}");
    Ok(())
}

/// An action that prints is no function of its step.
#[test]
fn a_recursive_action_with_an_effect_is_still_refused() -> TestResult {
    const LOUD: &str = r"RECURSIVE A(_)
A(k) == IF k = 0 THEN PrintT(x) /\ x' = (x + 1) % 3 ELSE A(k - 1)
";
    let read = read(
        &session(LOUD, "<>(x = 7)", false)?,
        &[0, 1, 2],
        Ending::Lasso { back_to: 0 },
    )?;
    assert!(matches!(read, Validation::Unsupported(_)), "{read:?}");
    Ok(())
}
