//! Evaluation errors a replay meets are weighed against the trace's claim:
//! a `CONSTRAINT` of the last state that raises the claimed error proves it,
//! and a step that only `Next` as a predicate cannot evaluate is generated.
use dive_eval::Options;
use dive_model::Recipe;
use dive_trace::{Check, Ending, Session, TraceDoc, Validation};
use serde_json::{Value, json};
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn validate(
    body: &str,
    config: &str,
    states: &[Value],
    ending: Ending,
    tlc: bool,
) -> Result<Validation, Box<dyn std::error::Error>> {
    let source =
        format!("---- MODULE Words ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n{body}\n====\n");
    let analysis = dive_sema::analyze_source("Words.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let ir = Arc::new(dive_ir::lower(&analysis)?);
    let config = dive_config::parse(&format!("INIT Init\nNEXT Next\n{config}\n"))
        .into_config()
        .ok_or("config")?;
    let options = if tlc { Options::tlc() } else { Options::dive() };
    let session = Session::new(Recipe::new(ir, config, options, true), None);
    let document = TraceDoc::behavior(states.to_vec())?.with_ending(ending);
    Ok(session.try_read(&document)?.0.validation)
}

fn failed(validation: &Validation, check: Check, state: usize) -> bool {
    matches!(validation, Validation::Invalid(f) if (f.check, f.state) == (check, state))
}

/// TLC's test model Github743: comparing `x' = "foo"` with TRUE is an error
/// under `--compat=tlc`, while TLC assigns `x'` in both disjuncts.
#[test]
fn a_disjunct_that_assigns_another_type_does_not_refute_a_step() -> TestResult {
    let body = "Init == x = \"foo\" /\\ y = 0\n\
                Next == \\/ /\\ x' = \"foo\" /\\ y' = y + 1\n\
                \x20       \\/ /\\ x' = TRUE /\\ y' = y + 2\n\
                Inv == y < 2";
    let state = |x: Value, y: i64| json!({"x": x, "y": y});
    for tlc in [false, true] {
        let check = |x: Value, y: i64| {
            validate(
                body,
                "INVARIANT Inv",
                &[state(json!("foo"), 0), state(x, y)],
                Ending::Invariant("Inv".into()),
                tlc,
            )
        };
        assert_eq!(check(json!(true), 2)?, Validation::Valid, "{tlc}");
        for (x, y) in [(json!(true), 3), (json!("foo"), 2), (json!(false), 2)] {
            let validation = check(x.clone(), y)?;
            assert!(
                failed(&validation, Check::Next, 1),
                "{x} {y} {tlc}: {validation:?}"
            );
        }
    }
    Ok(())
}

/// `x' = e` assigns `x'` only where the branch has not assigned it. After
/// that it is a comparison, so neither of its values makes a successor.
#[test]
fn a_second_assignment_in_a_branch_is_a_comparison() -> TestResult {
    let body = "Init == x = \"foo\" /\\ y = 0\n\
                Next == \\/ /\\ x' = TRUE /\\ y' = 1\n\
                \x20       \\/ /\\ x' = \"foo\" /\\ x' = \"bar\" /\\ y' = 2\n\
                Inv == y = 0";
    for tlc in [false, true] {
        for (x, y, valid) in [
            (json!(true), 1, true),
            (json!("foo"), 1, false),
            (json!("foo"), 2, false),
            (json!("bar"), 2, false),
            (json!(true), 2, false),
        ] {
            let states = [json!({"x": "foo", "y": 0}), json!({"x": x, "y": y})];
            let ending = Ending::Invariant("Inv".into());
            let validation = validate(body, "INVARIANT Inv", &states, ending, tlc)?;
            if valid {
                assert_eq!(validation, Validation::Valid, "{x} {y} {tlc}");
            } else {
                assert!(
                    failed(&validation, Check::Next, 1),
                    "{x} {y} {tlc}: {validation:?}"
                );
            }
        }
    }
    Ok(())
}

/// A step is refuted when generating the successors fails before reaching it.
#[test]
fn a_step_past_a_generation_error_is_refuted() -> TestResult {
    let validation = validate(
        "Init == x = 0 /\\ y = 0\n\
         Next == \\/ x' = 1 \\div 0 /\\ y' = 1\n\
         \x20       \\/ x' = 1 /\\ y' = 1\n\
         Inv == y = 0",
        "INVARIANT Inv",
        &[json!({"x": 0, "y": 0}), json!({"x": 1, "y": 1})],
        Ending::Invariant("Inv".into()),
        false,
    )?;
    assert!(failed(&validation, Check::Next, 1), "{validation:?}");
    Ok(())
}

#[test]
fn only_a_constraint_of_the_last_state_proves_the_error_it_raises() -> TestResult {
    let body = "Init == x = 0 /\\ y = 0\n\
                Next == x' = x + 1 /\\ y' = y\n\
                Bad == x # 2 \\/ 1 \\div 0 = 1\n\
                Asserted == x # 2 \\/ Assert(FALSE, \"two\")\n\
                Low == x < 2\n\
                Never == x < 1\n\
                BadStep == x' # 2 \\/ 1 \\div 0 = 1\n\
                Prop == [][BadStep]_x";
    let states: Vec<_> = (0..3).map(|x| json!({"x": x, "y": 0})).collect();
    let division = || Ending::Error {
        ec: Some("TLC_MODULE_DIVISION_BY_ZERO".into()),
    };
    let overflow = || Ending::Error {
        ec: Some("TLC_MODULE_OVERFLOW".into()),
    };
    for tlc in [false, true] {
        for (config, check) in [
            ("CONSTRAINT Bad", Check::Constraint),
            ("ACTION_CONSTRAINT BadStep", Check::ActionConstraint),
            ("INVARIANT Bad", Check::Invariant),
            ("PROPERTY Prop", Check::ImpliedAction),
            // The checks of a generated state run outside the model too.
            ("CONSTRAINT Low\nINVARIANT Bad", Check::Invariant),
        ] {
            let result = validate(body, config, &states, division(), tlc)?;
            if check == Check::Constraint {
                assert_eq!(result, Validation::Valid, "{config} {tlc}");
            } else {
                assert!(
                    matches!(&result, Validation::Unsupported(why) if why.contains(check.name())),
                    "{config} {tlc}: {result:?}"
                );
            }
            let result = validate(body, config, &states, overflow(), tlc)?;
            assert!(failed(&result, check, 2), "{config} {tlc}: {result:?}");
            let result = validate(body, config, &states, Ending::Assertion, tlc)?;
            assert!(failed(&result, check, 2), "{config} {tlc}: {result:?}");
        }
        let result = validate(body, "CONSTRAINT Asserted", &states, Ending::Assertion, tlc)?;
        assert_eq!(result, Validation::Valid, "{tlc}");
        // An earlier state outside the model, or a last one there that no
        // check fails on, never reaches the error.
        for (config, last, state) in [
            ("CONSTRAINT Never\nINVARIANT Bad", 2, 1),
            ("CONSTRAINT Never", 1, 1),
        ] {
            let result = validate(body, config, &states[..=last], division(), tlc)?;
            assert!(
                failed(&result, Check::Constraint, state),
                "{config} {tlc}: {result:?}"
            );
        }
        // An error raised before the last state is not the claimed end.
        let longer: Vec<_> = (0..4).map(|x| json!({"x": x, "y": 0})).collect();
        let result = validate(body, "INVARIANT Bad", &longer, division(), tlc)?;
        assert!(failed(&result, Check::Invariant, 2), "{tlc}: {result:?}");
    }
    Ok(())
}

/// A check that reads `TLCGet("level")` reads the search's level, which a
/// longer path to the same state does not have.
#[test]
fn an_error_raised_at_a_wrong_level_refutes_the_trace() -> TestResult {
    let short = "Init == x = 0 /\\ y = 0\n\
                 Next == x < 3 /\\ x' \\in {x + 1, 2} /\\ y' = y\n\
                 Bad == ~(x = 2 /\\ TLCGet(\"level\") = 3) \\/ 1 \\div 0 = 1\n\
                 Asserted == ~(x = 2 /\\ TLCGet(\"level\") = 3) \\/ Assert(FALSE, \"two\")";
    let cycle = "Init == x = 0 /\\ y = 0\n\
                 Next == x' = (x + 1) % 2 /\\ y' = y\n\
                 Bad == TLCGet(\"level\") < 4 \\/ 1 \\div 0 = 1\n\
                 BadStep == TLCGet(\"level\") < 3 \\/ 1 \\div 0 = 1\n\
                 Prop == [][BadStep]_x";
    let states =
        |xs: &[i64]| -> Vec<Value> { xs.iter().map(|x| json!({"x": x, "y": 0})).collect() };
    let division = || Ending::Error {
        ec: Some("TLC_MODULE_DIVISION_BY_ZERO".into()),
    };
    for tlc in [false, true] {
        for (body, config, xs, ending) in [
            (short, "INVARIANT Bad", &[0, 1, 2][..], division()),
            (short, "INVARIANT Asserted", &[0, 1, 2], Ending::Assertion),
            (cycle, "INVARIANT Bad", &[0, 1, 0, 1], division()),
            (cycle, "CONSTRAINT Bad", &[0, 1, 0, 1], division()),
            (
                cycle,
                "ACTION_CONSTRAINT BadStep",
                &[0, 1, 0, 1],
                division(),
            ),
            (cycle, "PROPERTY Prop", &[0, 1, 0, 1], division()),
            // Every check passes, at the wrong levels.
            (cycle, "INVARIANT Bad", &[0, 1, 0], division()),
        ] {
            let result = validate(body, config, &states(xs), ending, tlc)?;
            if xs.len() == 3 && body == cycle {
                // The last state may have been generated again, so only the
                // states before it need their levels.
                assert!(
                    matches!(&result, Validation::Unsupported(why) if why.contains("the steps were checked")),
                    "{config} {tlc}: {result:?}"
                );
                continue;
            }
            assert!(
                matches!(&result, Validation::Invalid(f) if f.detail.contains("breadth-first search")),
                "{config} {xs:?} {tlc}: {result:?}"
            );
        }
        // TLC evaluates a constraint on every successor, so the second path
        // to x = 2 raises the error at level 3.
        for (config, ending) in [
            ("CONSTRAINT Bad", division()),
            ("CONSTRAINT Asserted", Ending::Assertion),
        ] {
            let result = validate(short, config, &states(&[0, 1, 2]), ending, tlc)?;
            assert_eq!(result, Validation::Valid, "{config} {tlc}");
        }
    }
    Ok(())
}

/// TLC does not check the invariants of a state it has recorded, so one that
/// is false only at the later level does not refute an action property's error.
#[test]
fn an_unchecked_invariant_does_not_refute_a_property_error() -> TestResult {
    let body = "Init == x = 0 /\\ y = 0\n\
                Next == x < 3 /\\ x' \\in {x + 1, 2} /\\ y' = y\n\
                Low == ~(x = 2 /\\ TLCGet(\"level\") = 3)\n\
                Prop == [][~(x = 1 /\\ x' = 2) \\/ 1 \\div 0 = 1]_x";
    let states: Vec<_> = (0..3).map(|x| json!({"x": x, "y": 0})).collect();
    let ending = || Ending::Error {
        ec: Some("TLC_MODULE_DIVISION_BY_ZERO".into()),
    };
    for tlc in [false, true] {
        let result = validate(body, "INVARIANT Low\nPROPERTY Prop", &states, ending(), tlc)?;
        assert!(
            matches!(&result, Validation::Unsupported(why) if why.contains("action property")),
            "{tlc}: {result:?}"
        );
        let result = validate(body, "INVARIANT Low", &states, ending(), tlc)?;
        assert!(failed(&result, Check::Ending, 2), "{tlc}: {result:?}");
    }
    Ok(())
}

/// A forged longer path to a constraint's error is refuted for both endings,
/// whether the constraint, `Next` or both read the level.
#[test]
fn a_constraint_error_at_a_level_the_search_never_gives_is_refuted() -> TestResult {
    let body = |next: &str, fails: &str| {
        format!(
            "Init == x = 0 /\\ y = 0\n\
             Next == {next} /\\ y' = y\n\
             Bad == ~({fails}) \\/ 1 \\div 0 = 1\n\
             Asserted == ~({fails}) \\/ Assert(FALSE, \"level\")"
        )
    };
    let level = "TLCGet(\"level\")";
    let states =
        |xs: &[i64]| -> Vec<Value> { xs.iter().map(|x| json!({"x": x, "y": 0})).collect() };
    let cycle = "x' = (x + 1) % 2";
    // The search finds 0 and 1 at levels 1 and 2, so nothing is expanded at
    // level 3 and x = 2 is never generated.
    let late = format!("(x' = (x + 1) % 2 \\/ ({level} = 3 /\\ x' = 2))");
    let bounded = format!("{level} < 9 /\\ x' = (x + 1) % 2");
    let chain = format!("{level} < 9 /\\ x' = x + 1");
    let deep = format!("{level} = 4");
    let third = format!("x = 2 /\\ {level} = 3");
    for tlc in [false, true] {
        for (next, fails, xs, valid) in [
            (cycle, &*deep, &[0, 1, 0, 1][..], false),
            (&*bounded, &*deep, &[0, 1, 0, 1], false),
            (&*late, "x = 2", &[0, 1, 0, 2], false),
            (&*chain, &*third, &[0, 1, 2], true),
            (&*chain, "x = 2", &[0, 1, 2], true),
        ] {
            for (config, ending) in [
                (
                    "CONSTRAINT Bad",
                    Ending::Error {
                        ec: Some("TLC_MODULE_DIVISION_BY_ZERO".into()),
                    },
                ),
                ("CONSTRAINT Asserted", Ending::Assertion),
            ] {
                let result = validate(&body(next, fails), config, &states(xs), ending, tlc)?;
                if valid {
                    assert_eq!(result, Validation::Valid, "{next} {fails} {config} {tlc}");
                } else {
                    assert!(
                        matches!(&result, Validation::Invalid(f) if f.state == 2 && f.detail.contains("breadth-first search")),
                        "{next} {fails} {config} {tlc}: {result:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// A constant bound to a definition that reads the level is read at each
/// state's own level, so a step it forbids there is still refuted.
#[test]
fn a_constant_that_reads_the_level_does_not_admit_a_later_step() -> TestResult {
    let body = |bound: i64| {
        format!(
            "CONSTANT C\nD == TLCGet(\"level\") < {bound}\nInit == x = 0 /\\ y = 0\n\
             Next == C /\\ x' = x + 1 /\\ y' = y\nInv == x < 2"
        )
    };
    let states: Vec<_> = (0..3).map(|x| json!({"x": x, "y": 0})).collect();
    for tlc in [false, true] {
        for (bound, valid) in [(3, true), (2, false)] {
            let config = "INVARIANT Inv\nCONSTANT C <- D";
            let ending = Ending::Invariant("Inv".into());
            let result = validate(&body(bound), config, &states, ending, tlc)?;
            if valid {
                assert_eq!(result, Validation::Valid, "{tlc}");
            } else {
                assert!(failed(&result, Check::Next, 2), "{tlc}: {result:?}");
            }
        }
    }
    Ok(())
}
