//! `Cost(a) = 1` in a configuration gives a constant operator its values,
//! with the results of TLC in every strategy (#2193).

use std::path::PathBuf;
use std::process::Command;

type TestResult = Result<(), Box<dyn std::error::Error>>;

const STRATEGIES: [&[&str]; 5] = [
    &["--workers=1"],
    &["--compat=tlc"],
    &["--strategy", "auto"],
    &["--strategy", "symbolic"],
    &["--strategy", "compiled"],
];

fn check(
    folder: &std::path::Path,
    config: &str,
    strategy: &[&str],
) -> std::io::Result<(i32, String)> {
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(folder)
        .env_remove("DIVE_COMPAT")
        .args(["check", "OperatorTable.tla", "--config", config])
        .args(["--output", "json"])
        .args(strategy)
        .output()?;
    Ok((output.status.code().unwrap_or(-1), format!("{output:?}")))
}

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/cfg-operator-tables/specifications/OperatorTable")
}

/// The exit codes are those of the TLC goldens. `Broken` violates its
/// invariant only with the listed values.
#[test]
fn every_strategy_reads_the_listed_values() -> TestResult {
    for (config, exit) in [("Table.cfg", 0), ("Definition.cfg", 0), ("Broken.cfg", 12)] {
        for strategy in STRATEGIES {
            let (got, output) = check(&corpus(), config, strategy)?;
            assert_eq!(got, exit, "{config} {strategy:?}: {output}");
        }
    }
    Ok(())
}

/// TLC ends both with 75: `Cost(c)` has no row, and `Cost("x")` is compared
/// with `Cost(1)`. A symbolic strategy may refuse them, and the default
/// profile the second, but none gives another answer.
#[test]
fn an_application_without_a_row_is_an_error() -> TestResult {
    let folder = std::env::temp_dir().join(format!("dive-operator-table-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    std::fs::copy(
        corpus().join("OperatorTable.tla"),
        folder.join("OperatorTable.tla"),
    )?;
    let table = std::fs::read_to_string(corpus().join("Table.cfg"))?;
    std::fs::write(
        folder.join("Missing.cfg"),
        table.replace("  Cost(c) = 0\n", ""),
    )?;
    std::fs::write(
        folder.join("Kinds.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Bounded\nCONSTANTS\n  Nodes = {1, 2}\n  Start = 1\n  \
         Cost(\"x\") = 1\n  Cost(1) = 2\n  Link(1, 1) = TRUE\n  Link(1, 2) = FALSE\n",
    )?;
    for (config, exact) in [("Missing.cfg", &[0, 1, 2][..]), ("Kinds.cfg", &[1])] {
        for (index, strategy) in STRATEGIES.into_iter().enumerate() {
            let (got, output) = check(&folder, config, strategy)?;
            let certain = exact.contains(&index);
            assert!(
                got == 75 || !certain && got == 3,
                "{config} {strategy:?}: {output}"
            );
        }
    }
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}
