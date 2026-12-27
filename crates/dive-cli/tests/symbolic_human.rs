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
