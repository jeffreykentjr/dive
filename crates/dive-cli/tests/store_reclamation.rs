//! Real CLI value reclamation and recovery keep the observed safety result.
use std::path::Path;
use std::process::Command;

fn check(
    file: &Path,
    flags: &[&str],
    tlc: bool,
) -> Result<(i32, serde_json::Value), Box<dyn std::error::Error>> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_dive"));
    command.arg("check").arg(file).args([
        "--engine", "core", "--seed", "7", "--fp", "0", "--output", "json",
    ]);
    command.args(flags);
    if tlc {
        command.arg("--compat=tlc");
    }
    let output = command.output()?;
    Ok((
        output.status.code().ok_or("signal")?,
        serde_json::from_slice(&output.stdout)?,
    ))
}

#[test]
fn command_and_fresh_process_recovery_reclaim_values() -> Result<(), Box<dyn std::error::Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let counter = root.join("../../docs/user/examples/Counter.tla");
    let chain = root.join("../dive-api/tests/fixtures/core-retention/RetainedChain.tla");
    for tlc in [false, true] {
        let (_, smoke) = check(
            &counter,
            &[
                "--store-compact-bytes",
                "0",
                "--frontier-memory-bytes",
                "0",
                "--predecessor-memory-bytes",
                "0",
            ],
            tlc,
        )?;
        assert_eq!(smoke["verdict"], "success");
        let (base_exit, base) = check(&chain, &["--store", "exact", "--workers", "4"], tlc)?;
        let archive =
            std::env::temp_dir().join(format!("dive-cli-reclaim-{}-{tlc}.cp", std::process::id()));
        let archive_text = archive.to_str().ok_or("archive path")?;
        let (_, paused) = check(
            &chain,
            &[
                "--store",
                "exact",
                "--checkpoint",
                archive_text,
                "--checkpoint-after-levels",
                "8",
                "--checkpoint-counters",
                "retain",
            ],
            tlc,
        )?;
        assert_eq!(
            paused["checkpoint"]["status"], "paused-incomplete",
            "{paused}"
        );
        let (exit, actual) = check(
            &chain,
            &[
                "--store",
                "exact",
                "--workers",
                "8",
                "--recover",
                archive_text,
                "--checkpoint-counters",
                "retain",
                "--store-compact-bytes",
                "0",
                "--frontier-memory-bytes",
                "0",
                "--predecessor-memory-bytes",
                "0",
            ],
            tlc,
        )?;
        assert_eq!(exit, base_exit);
        for field in ["verdict", "property", "statistics", "counterexample", "tlc"] {
            assert_eq!(actual[field], base[field], "{field}");
        }
        assert_eq!(actual["checkpoint"]["status"], "recovered");
        assert!(
            actual["core"]["metrics"]["store_reclamation"]["collections"]
                .as_u64()
                .is_some_and(|n| n >= 50)
        );
        std::fs::remove_file(archive)?;
    }
    Ok(())
}

/// The set of state 20 has no order (#2853), also after its values moved to
/// another store. The invariant that chooses from it ends the check with its
/// error and a trace to that state (#2940).
#[test]
fn a_set_without_an_order_is_found_after_reclamation_and_recovery()
-> Result<(), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-cli-order-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    for (last, expected) in [(19, 0), (30, 76)] {
        let file = folder.join("Sets.tla");
        std::fs::write(
            &file,
            format!(
                "---- MODULE Sets ----\nEXTENDS Integers\nVARIABLES x, s\n\
                 At(i) == IF i = 20 THEN {{<<1, 2>>, <<\"a\", 3>>}} ELSE {{<<i, 2>>, <<i, 3>>}}\n\
                 Init == x = 0 /\\ s = At(0)\n\
                 Next == x < {last} /\\ x' = x + 1 /\\ s' = At(x + 1)\n\
                 Inv == (CHOOSE e \\in s : TRUE)[2] = 2\n====\n"
            ),
        )?;
        std::fs::write(
            folder.join("Sets.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )?;
        let archive = folder.join(format!("{last}.cp"));
        let archive = archive.to_str().ok_or("archive path")?;
        let reclaim = [
            "--store-compact-bytes",
            "0",
            "--frontier-memory-bytes",
            "0",
            "--predecessor-memory-bytes",
            "0",
        ];
        let (exit, whole) = check(&file, &reclaim, false)?;
        assert_eq!(exit, expected, "{whole}");
        let kept = ["--store", "exact", "--checkpoint-counters", "retain"];
        let first = ["--checkpoint", archive, "--checkpoint-after-levels", "8"];
        let (_, paused) = check(&file, &[&kept[..], &first[..]].concat(), false)?;
        assert_eq!(
            paused["checkpoint"]["status"], "paused-incomplete",
            "{paused}"
        );
        let rest = [&kept[..], &["--recover", archive][..], &reclaim[..]].concat();
        let (exit, rest) = check(&file, &rest, false)?;
        assert_eq!(exit, expected, "{rest}");
        for report in [&whole, &rest] {
            if expected == 76 {
                assert_eq!(report["error_site"], "invariant", "{report}");
                assert_eq!(report["counterexample"]["length"], 21, "{report}");
                assert_eq!(report["counterexample"]["validation"], "valid", "{report}");
            }
        }
    }
    std::fs::remove_dir_all(folder)?;
    Ok(())
}
