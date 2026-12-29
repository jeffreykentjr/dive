//! `dive simulate` on models where one action of `Next` has no value on a
//! state from which another action goes on (#2702).

use std::collections::BTreeSet;
use std::process::Command;

type Checked<T = ()> = Result<T, Box<dyn std::error::Error>>;

struct Directory(std::path::PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The exit codes of single-trace runs with 24 seeds.
fn exits(name: &str, definitions: &str, config: &str, profile: &str) -> Checked<BTreeSet<i32>> {
    let folder = Directory(std::env::temp_dir().join(format!(
        "dive-simulate-other-{name}-{profile}-{}",
        std::process::id()
    )));
    let _ = std::fs::remove_dir_all(&folder.0);
    std::fs::create_dir_all(&folder.0)?;
    std::fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n{definitions}\n====\n"
        ),
    )?;
    std::fs::write(
        folder.0.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}"),
    )?;
    let mut found = BTreeSet::new();
    for seed in 1..=24 {
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .args([
                "simulate", "M.tla", "--config", "M.cfg", "--traces", "1", "--depth", "8",
            ])
            .args(["--seed", &seed.to_string()])
            .current_dir(&folder.0)
            .env("DIVE_COMPAT", profile)
            .output()?;
        found.insert(output.status.code().ok_or("no exit code")?);
    }
    Ok(found)
}

const TWO: &str = "A == x = 1 /\\ x' = 1 \\div 0\nB == x < 3 /\\ x' = x + 1\nNext == A \\/ B";

#[test]
fn a_trace_past_the_error_of_an_action_not_drawn_is_reported() -> Checked {
    for (profile, violated, temporal, failed) in [("dive", 10, 10, 13), ("tlc", 12, 13, 255)] {
        // The trace ends well, or in the error of `A` when `A` is drawn.
        assert_eq!(
            exits("sample", TWO, "", profile)?,
            BTreeSet::from([0, failed])
        );
        let found = exits(
            "invariant",
            &format!("{TWO}\nInv == x # 3"),
            "INVARIANT Inv\n",
            profile,
        )?;
        assert_eq!(found, BTreeSet::from([violated, failed]));
        let found = exits(
            "values",
            "Next == \\E i \\in 1..3 : x' = i + 0 * (1 \\div ((2 - i) * (2 - i)))\nInv == x # 3",
            "INVARIANT Inv\n",
            profile,
        )?;
        assert!(
            found.contains(&violated) && found.is_subset(&BTreeSet::from([0, violated, failed])),
            "{found:?}"
        );
        // A lasso past the error is validated as a whole word.
        let found = exits(
            "lasso",
            "A == x = 1 /\\ x' = 1 \\div 0\nB == x' = (x + 1) % 3\nNext == A \\/ B\nP == <>(x = 5)",
            "PROPERTY P\n",
            profile,
        )?;
        assert!(
            found.contains(&temporal) && found.is_subset(&BTreeSet::from([temporal, failed])),
            "{found:?}"
        );
    }
    Ok(())
}
