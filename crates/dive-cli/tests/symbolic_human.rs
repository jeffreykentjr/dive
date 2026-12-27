//! Explicit human output retains the strategy's result and exit convention.

use std::path::Path;
use std::process::{Command, Output};
type Checked = Result<(), Box<dyn std::error::Error>>;

fn dive(dir: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(dir)
        .env_remove("DIVE_COMPAT")
        .args(args)
        .output()
}

const SOURCE: &str = r"---- MODULE Readable ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Step(i) == i = x+1 /\ x' = i
Next == \E i \in 1..3 : Step(i)
Inv == x < 2
====
";

#[test]
fn readable_results_include_the_replayed_steps_and_bound() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-human-symbolic-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Readable.tla"), SOURCE)?;
    std::fs::write(
        dir.join("Readable.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n",
    )?;
    let base = ["check", "Readable.tla", "--output", "human", "--strategy"];
    for extra in [
        &["symbolic"][..],
        &["compiled"],
        &["symbolic-path", "--path-bound", "3"],
    ] {
        let out = dive(&dir, &[&base[..], extra].concat())?;
        assert_eq!(out.status.code(), Some(12), "{out:?}");
        let text = String::from_utf8(out.stdout)?;
        for word in [
            "invariant-violation",
            "Invariant Inv is violated.",
            "State 1: <Initial predicate>",
            "Step(1)",
            "Step(2)",
            "x = 0",
            "x = 2",
            "Trace validated.",
        ] {
            assert!(text.contains(word), "{word}: {text}");
        }
        assert!(!text.contains("\"states\""));
    }
    let out = dive(
        &dir,
        &[&base[..], &["symbolic-path", "--path-bound", "1"]].concat(),
    )?;
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8(out.stdout)?;
    for word in ["bounded-safe", "Bound 1", "Model proved: false"] {
        assert!(text.contains(word), "{text}");
    }
    let saved = dive(
        &dir,
        &[
            &base[..],
            &["symbolic", "--trace", "out.json", "--exit-codes", "native"],
        ]
        .concat(),
    )?;
    assert_eq!(saved.status.code(), Some(10), "{saved:?}");
    let text = String::from_utf8(saved.stdout)?;
    assert!(text.contains("Counterexample: out.json"), "{text}");
    assert!(dir.join("out.json").exists());
    assert!(!text.contains("State 1:"));
    let result = dive(
        &dir,
        &[
            &base[..],
            &[
                "symbolic-path",
                "--path-bound",
                "1",
                "--type-invariant",
                "Typo",
            ],
        ]
        .concat(),
    )?;
    assert_eq!(result.status.code(), Some(3), "{result:?}");
    let text = String::from_utf8(result.stdout)?;
    assert!(
        text.contains("unsupported") && text.contains("Typo"),
        "{text}"
    );
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

/// A folder with a counter that can fail in two ways and one that cannot.
fn counters(name: &str) -> std::io::Result<std::path::PathBuf> {
    let dir = std::env::temp_dir().join(format!("dive-human-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("Count.tla"),
        r"---- MODULE Count ----
EXTENDS Naturals
VARIABLE x
Layout == x \in 0..5
Init == x = 0
Stay == UNCHANGED x
Move == x < 4 /\ x' = x + 1
Next == Stay \/ Move
Even == x \in {0, 2, 4}
Small == x < 2
Other == x = 1
Safe == x <= 4
====
",
    )?;
    Ok(dir)
}

fn shown(dir: &Path, config: &str, args: &[&str], exit: i32) -> std::io::Result<String> {
    std::fs::write(
        dir.join("Count.cfg"),
        format!("INIT Init\nNEXT Next\n{config}"),
    )?;
    let base = ["check", "Count.tla", "--output", "human", "--strategy"];
    let out = dive(dir, &[&base[..], args].concat())?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {out:?}");
    Ok(text)
}

#[test]
fn a_failed_induction_shows_its_states_as_possibly_unreachable() -> Checked {
    let dir = counters("induction")?;
    let named = |candidate, property| {
        [
            "symbolic",
            "--prove-inductive",
            "--type-invariant",
            "Layout",
            "--candidate",
            candidate,
            "--property",
            property,
        ]
    };
    let config = "INVARIANT Layout Safe\n";
    let step = shown(&dir, config, &named("Even", "Safe"), 3)?;
    for word in [
        "Result: induction-inconclusive",
        "Candidate: Even",
        "which satisfies Even, breaks Even",
        "may be unreachable, so it is not a counterexample",
        "State 1: <assumed state>",
        "State 2: <unlabeled step>",
        "Failing action: Move",
    ] {
        assert!(step.contains(word), "{word}: {step}");
    }
    let state = shown(&dir, config, &named("Layout", "Safe"), 3)?;
    assert!(
        state.contains("this state satisfies Layout but not Safe. It may be unreachable"),
        "{state}"
    );
    assert!(
        state.contains("x = 5") && !state.contains("State 2"),
        "{state}"
    );
    let initial = shown(&dir, config, &named("Other", "Safe"), 3)?;
    assert!(
        initial.contains("Other is false in an initial state.")
            && initial.contains("State 1: <Initial predicate>")
            && initial.contains("x = 0")
            && !initial.contains("unreachable"),
        "{initial}"
    );
    for text in [step, state, initial] {
        assert!(
            !text.contains("Error:") && !text.contains("behavior up to"),
            "{text}"
        );
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn a_sampled_path_shows_its_seed_and_states() -> Checked {
    let dir = counters("sample")?;
    let sample = [
        "symbolic-path",
        "--path-bound",
        "3",
        "--simulate",
        "--seed",
        "42",
    ];
    let text = shown(&dir, "INVARIANT Layout\n", &sample, 0)?;
    for word in [
        "Seed: 42",
        "The sampled path is:",
        "State 1: <Initial predicate>",
        "State 4: ",
    ] {
        assert!(text.contains(word), "{word}: {text}");
    }
    assert!(!text.contains("Error:"), "{text}");
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn every_requested_counterexample_is_shown() -> Checked {
    let dir = counters("several")?;
    let several = ["symbolic-path", "--path-bound", "4", "--max-error", "3"];
    let text = shown(&dir, "INVARIANT Layout Small\n", &several, 12)?;
    for number in 1..=3 {
        assert!(
            text.contains(&format!("Counterexample {number} of 3")),
            "{text}"
        );
    }
    assert_eq!(
        text.matches("Invariant Small is violated.").count(),
        3,
        "{text}"
    );
    assert_eq!(
        text.matches("State 1: <Initial predicate>").count(),
        3,
        "{text}"
    );
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
