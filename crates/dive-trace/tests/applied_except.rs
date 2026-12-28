//! `[f EXCEPT ![i] = v][x]` as an action: replay reads the updated entry
//! where TLC enumerates the body it had before (D-080, #2586), in steps and
//! in `ENABLED`.
use dive_eval::Options;
use dive_model::Recipe;
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn session(next: &str, tlc: bool) -> Result<Session, String> {
    let source = format!(
        "---- MODULE Step ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x \\in 0..2\nNext == {next}\n====\n"
    );
    let analysis = dive_sema::analyze_source("Step.tla", &source, &dive_sema::Options::default());
    if !analysis.accepted() {
        return Err(format!("{next}: {:?}", analysis.diagnostics()));
    }
    let config = dive_config::parse("INIT Init\nNEXT Next\n")
        .into_config()
        .ok_or("config")?;
    let ir = dive_ir::lower(&analysis).map_err(|e| e.to_string())?;
    let options = if tlc { Options::tlc() } else { Options::dive() };
    let recipe = Recipe::new(Arc::new(ir), config, options, false);
    Ok(Session::new(recipe, None))
}

fn read(
    session: &Session,
    word: &[i64],
    ending: Ending,
) -> Result<Validation, Box<dyn std::error::Error>> {
    let states = word.iter().map(|x| json!({ "x": x })).collect();
    let doc = TraceDoc::behavior(states)?.with_ending(ending);
    Ok(session.try_read(&doc)?.0.validation)
}

/// The next states of 0 and of 1, for each action. Every state is tried, so
/// a step TLC takes because it ignores the update is refuted.
#[test]
fn replay_reads_the_updated_entry() -> TestResult {
    let all = "[k \\in 0..1 |-> TRUE]";
    let cases: [(String, [&[i64]; 2]); 14] = [
        // A key that hits, and one that misses.
        (
            format!("x' = 1 - x /\\ [{all} EXCEPT ![0] = FALSE][x]"),
            [&[], &[0]],
        ),
        (
            format!("[{all} EXCEPT ![0] = FALSE][x] /\\ x' = 1 - x"),
            [&[], &[0]],
        ),
        (
            "x' = 1 - x /\\ [[k \\in 0..1 |-> FALSE] EXCEPT ![x] = x = 0][x]".into(),
            [&[1], &[]],
        ),
        // The last update of a key counts.
        (
            format!("x' = 2 /\\ [{all} EXCEPT ![0] = TRUE, ![0] = FALSE][x]"),
            [&[], &[2]],
        ),
        (
            format!("x' = 2 /\\ [{all} EXCEPT ![0] = FALSE, ![0] = TRUE][x]"),
            [&[2], &[2]],
        ),
        (
            format!("x' = 2 /\\ [[{all} EXCEPT ![1] = FALSE] EXCEPT ![0] = FALSE][x]"),
            [&[], &[]],
        ),
        // `@` is the entry before the update.
        (
            "x' = 2 /\\ [[k \\in 0..1 |-> k = 0] EXCEPT ![x] = ~@][x]".into(),
            [&[], &[2]],
        ),
        (
            format!("x' = 2 /\\ [{all} EXCEPT ![0] = ~@, ![0] = ~@][x]"),
            [&[2], &[2]],
        ),
        // An update inside the entry.
        (
            format!("x' = 2 /\\ [[j \\in 0..1 |-> {all}] EXCEPT ![0][1] = FALSE][x][1]"),
            [&[], &[2]],
        ),
        (
            format!("x' = 2 /\\ [[j \\in 0..1 |-> {all}] EXCEPT ![0][1] = FALSE][0][x]"),
            [&[2], &[]],
        ),
        // Two arguments.
        (
            "x' = 2 /\\ [[i \\in 0..1, j \\in 0..1 |-> TRUE] EXCEPT ![0, 1] = FALSE][0, x]".into(),
            [&[2], &[]],
        ),
        (
            "x' = 2 /\\ [[<<i, j>> \\in (0..1) \\X (0..1) |-> TRUE] EXCEPT ![<<1, x>>] = FALSE][x, x]"
                .into(),
            [&[2], &[]],
        ),
        // A key outside the domain adds no entry.
        (
            format!("x' = 2 /\\ [{all} EXCEPT ![2] = FALSE][x]"),
            [&[2], &[2]],
        ),
        // Its value is not read either.
        (
            format!("x' = 2 /\\ [{all} EXCEPT ![2] = Head(<<>>)][x]"),
            [&[2], &[2]],
        ),
    ];
    for tlc in [false, true] {
        for (next, successors) in &cases {
            let model = session(next, tlc)?;
            for (from, to) in (0_i64..).zip(successors) {
                for state in 0..3 {
                    let step = read(&model, &[from, state], Ending::Behavior)?;
                    let context = format!("{next}: {from} to {state}, tlc {tlc}: {step:?}");
                    if to.contains(&state) {
                        assert_eq!(step, Validation::Valid, "{context}");
                    } else {
                        assert!(matches!(step, Validation::Invalid(_)), "{context}");
                    }
                }
                let stuck = read(&model, &[from], Ending::Deadlock)?;
                let context = format!("{next}: deadlock in {from}, tlc {tlc}: {stuck:?}");
                if to.is_empty() {
                    assert_eq!(stuck, Validation::Valid, "{context}");
                } else {
                    assert!(matches!(stuck, Validation::Invalid(_)), "{context}");
                }
            }
        }
    }
    Ok(())
}

/// An `EXCEPT` of a function of several arguments has a value, also at an
/// entry that no update names. It was refused.
#[test]
fn an_update_of_several_arguments_is_read() -> TestResult {
    let cases = [
        (
            "[[i \\in 0..1, j \\in 0..1 |-> i + j] EXCEPT ![x, 0] = 2][1, 0]",
            [1, 2],
        ),
        (
            "[[<<i, j>> \\in (0..1) \\X (0..1) |-> i + j] EXCEPT ![<<x, 0>>] = @ + 1][<<1, 0>>]",
            [1, 2],
        ),
    ];
    for tlc in [false, true] {
        for (value, successors) in cases {
            let model = session(&format!("x' = {value}"), tlc)?;
            for (from, to) in (0_i64..).zip(successors) {
                for state in 0..3 {
                    let step = read(&model, &[from, state], Ending::Behavior)?;
                    let context = format!("{value}: {from} to {state}, tlc {tlc}: {step:?}");
                    assert_eq!(step == Validation::Valid, state == to, "{context}");
                }
            }
        }
    }
    Ok(())
}

/// Where the applied value, a key or the entry has no value, no step and no
/// deadlock is confirmed. Evaluation also stops at an update without a value
/// of another entry of the domain, as in Core and TLC.
#[test]
fn an_entry_without_a_value_confirms_nothing() -> TestResult {
    let all = "[k \\in 0..1 |-> TRUE]";
    for tlc in [false, true] {
        for next in [
            format!("x' = 2 /\\ [{all} EXCEPT ![x] = Head(<<>>)][x]"),
            format!("x' = 2 /\\ [{all} EXCEPT ![1 - x] = Head(<<>>)][x]"),
            format!("x' = 2 /\\ [{all} EXCEPT ![x] = 3][x]"),
            format!("x' = 2 /\\ [{all} EXCEPT ![Head(<<>>)] = TRUE][x]"),
            format!("x' = 2 /\\ [{all} EXCEPT ![2] = TRUE][2]"),
            format!("x' = 2 /\\ [{all} EXCEPT ![x] = TRUE][x + 5]"),
            format!("x' = 2 /\\ [[j \\in 0..1 |-> {all}] EXCEPT ![x][1] = FALSE][x]"),
        ] {
            let model = session(&next, tlc)?;
            for from in 0..2 {
                for (word, ending) in [
                    (&[from, 2][..], Ending::Behavior),
                    (&[from], Ending::Deadlock),
                ] {
                    let read = read(&model, word, ending)?;
                    assert_ne!(read, Validation::Valid, "{next}: {word:?}, tlc {tlc}");
                }
            }
        }
    }
    Ok(())
}
