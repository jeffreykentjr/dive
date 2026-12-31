//! `--time-limit` stops comparisons of deeply nested sets that share their
//! parts, in the check and in the confirmation of what it found (#2939).

use std::process::Command;

/// The exit of a check of `claim` with a limit of one second, and its report.
fn check(
    name: &str,
    claim: &str,
) -> Result<(Option<i32>, serde_json::Value), Box<dyn std::error::Error>> {
    let folder =
        std::env::temp_dir().join(format!("dive-nested-stops-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    std::fs::write(
        folder.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    std::fs::write(
        folder.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
             RECURSIVE Nest(_)\n\
             Nest(n) == IF n = 0 THEN {{{{1}}, {{2}}}} ELSE LET p == Nest(n - 1) IN {{p, p \\cup {{{{n + 5}}}}}}\n\
             Ch(s) == CHOOSE e \\in s : TRUE\n\
             Init == x = 0\nNext == x < 1 /\\ x' = x + 1\n\
             Inv == x = 1 => ({claim})\n====\n"
        ),
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--time-limit", "1s", "--output", "json"])
        .output()?;
    std::fs::remove_dir_all(&folder)?;
    let report = serde_json::from_slice(&output.stdout)?;
    Ok((output.status.code(), report))
}

/// At depth 40 no check ends without a stop inside a comparison. At depth 20
/// one takes minutes.
#[test]
fn a_time_limit_stops_comparisons_of_nested_sets() -> Result<(), Box<dyn std::error::Error>> {
    for (i, claim) in [
        r"Cardinality(Ch({Nest(40), Nest(40) \cup {1..3}})) > 0",
        r"Cardinality({Nest(40), Nest(40) \cup {1..3}}) > 0",
        r"Nest(40) \cup {1..3} # Nest(40) \cup {1..4}",
        r"Cardinality(Ch({Nest(20), Nest(20) \cup {1..3}})) > 0",
    ]
    .iter()
    .enumerate()
    {
        for (name, claim) in [
            ("claim", (*claim).to_owned()),
            ("not", format!("~({claim})")),
        ] {
            let (exit, report) = check(&format!("{name}-{i}"), &claim)?;
            assert_eq!(exit, Some(5), "{claim}: {report}");
            assert_eq!(report["verdict"], "stopped", "{claim}: {report}");
            assert_eq!(report["stopped"]["resource"], "time", "{claim}: {report}");
        }
    }
    Ok(())
}
