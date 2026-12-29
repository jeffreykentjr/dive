//! Boundary memory observations use the existing stopped wire result.
use std::process::Command;

#[test]
fn explicit_one_byte_ceiling_is_enforced_in_native_and_tlc_transports()
-> Result<(), Box<dyn std::error::Error>> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let binary =
        std::env::var_os("DIVE_TEST_CLI").unwrap_or_else(|| env!("CARGO_BIN_EXE_dive").into());
    for transport in ["check", "tlc"] {
        let mut command = Command::new(&binary);
        command
            .current_dir(&root)
            .args([
                transport,
                "docs/user/examples/Counter.tla",
                "--output=json",
                "--max-memory=1",
            ])
            .env_remove("DIVE_COMPAT")
            .env_remove("DIVE_CHAOS");
        if transport == "check" {
            command.arg("--time-limit=none");
        }
        let output = command.output()?;
        assert_eq!(output.status.code(), Some(5), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let json: serde_json::Value = serde_json::from_slice(&output.stdout)?;
        assert_eq!(json["schema_version"], 5);
        assert_eq!(json["verdict"], "stopped");
        assert_eq!(json["stopped"]["phase"], "check-startup");
        assert_eq!(json["stopped"]["resource"], "memory");
        assert_eq!(json["stopped"]["limit"], 1);
        assert_eq!(json["check_kind"], "safety");
        assert!(json["execution"].is_null());
        assert_eq!(json["resources"]["checking_started"], false);
        assert!(json["statistics"].is_null());
        assert!(json["counterexample"].is_null());
        assert!(json["tlc"].is_null());
        assert_eq!(json["resources"]["memory"]["initial_sampled"], true);
        assert_eq!(json["resources"]["memory"]["final_sampled"], true);
    }
    Ok(())
}

#[test]
fn memory_measurement_diagnostic_has_a_registered_cli_explanation()
-> Result<(), Box<dyn std::error::Error>> {
    let binary =
        std::env::var_os("DIVE_TEST_CLI").unwrap_or_else(|| env!("CARGO_BIN_EXE_dive").into());
    let output = Command::new(binary)
        .args(["explain", "DIVE-R0002", "--output", "json"])
        .output()?;
    assert!(output.status.success(), "{output:?}");
    let json: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert_eq!(json["known"], true);
    assert_eq!(json["code"], "DIVE-R0002");
    assert!(
        json["explanation"]["remediation"]
            .as_str()
            .is_some_and(|help| help.contains("--max-memory=none"))
    );
    assert!(json.get("verdict").is_none());
    Ok(())
}

/// One model in which every part of a run can need a set of 8^8 functions.
/// It has fewer elements than dive's fixed limit and takes over 2 GiB.
const LARGE: &str = r"---- MODULE Large ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
Big == {f \in [1..8 -> 1..8] : TRUE}
Needed == Cardinality({f \in [1..8 -> 1..8] : x \in Nat}) > 0
Unused == Cardinality(Big)
Init == x = 0
InitNeeds == Init /\ Needed
Next == x < 3 /\ x' = x + 1
NextNeeds == Next /\ (x = 2 => Needed)
Prints == PrintT(x) /\ NextNeeds
Invariant == x = 2 => Needed
Live == <>[]Needed
Reached == <>(x = 1)
====
";

fn check_large(
    name: &str,
    module: &str,
    config: &str,
    args: &[&str],
) -> Result<(Option<i32>, serde_json::Value), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-over-limit-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Large.tla"), module)?;
    std::fs::write(
        dir.join("Large.cfg"),
        format!("{config}CHECK_DEADLOCK FALSE\n"),
    )?;
    let binary =
        std::env::var_os("DIVE_TEST_CLI").unwrap_or_else(|| env!("CARGO_BIN_EXE_dive").into());
    let output = Command::new(binary)
        .current_dir(&dir)
        .args([args[0], "Large.tla", "--output", "json"])
        .args(&args[1..])
        .env_remove("DIVE_COMPAT")
        .env_remove("DIVE_CHAOS")
        .output()?;
    let json = serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("{name}: {error}: {output:?}"))?;
    std::fs::remove_dir_all(&dir)?;
    Ok((output.status.code(), json))
}

/// A run that ends because a set does not fit the limit is a stop with the
/// progress made so far, wherever the set is needed. The message names it.
#[test]
fn a_set_over_the_limit_stops_the_run() -> Result<(), Box<dyn std::error::Error>> {
    let assume = LARGE.replace("====\n", "ASSUME Cardinality(Big) > 0\n====\n");
    let printed = LARGE.replace(
        "====\n",
        "ASSUME PrintT(1) /\\ Cardinality(Big) > 0\n====\n",
    );
    let ordinary = "INIT Init\nNEXT Next\n";
    let run = |name, config, phase, distinct| (name, LARGE, config, phase, distinct);
    let (search, startup) = ("safety-search", "check-startup");
    // The configuration, its phase, and the distinct states found before
    // the stop where the report has statistics.
    let cases = [
        run("init", "INIT InitNeeds\nNEXT Next\n", search, Some(0)),
        run("next", "INIT Init\nNEXT NextNeeds\n", search, Some(3)),
        run("prints", "INIT Init\nNEXT Prints\n", search, Some(3)),
        run(
            "inv",
            "INIT Init\nNEXT Next\nINVARIANT Invariant\n",
            search,
            Some(3),
        ),
        run(
            "capture",
            "INIT Init\nNEXT NextNeeds\nPROPERTY Reached\n",
            "graph-capture",
            Some(3),
        ),
        run(
            "live",
            "INIT Init\nNEXT Next\nPROPERTY Live\n",
            "temporal-analysis",
            Some(4),
        ),
        ("assume", &assume, ordinary, startup, None),
        ("printed", &printed, ordinary, startup, None),
    ];
    for (name, module, config, phase, distinct) in cases {
        for mode in [
            &["--workers=1"][..],
            &["--workers=4"],
            &["--workers=1", "--compat=tlc"],
        ] {
            let args = [&["check", "--max-memory=512m"][..], mode].concat();
            let (exit, json) = check_large(name, module, config, &args)?;
            assert_eq!(exit, Some(5), "{name} {mode:?}: {json:#}");
            assert_eq!(json["verdict"], "stopped", "{name}: {json:#}");
            let stopped = &json["stopped"];
            assert_eq!(stopped["resource"], "memory", "{name}: {json:#}");
            assert_eq!(stopped["limit"], 512 << 20, "{name}: {json:#}");
            assert_eq!(stopped["phase"], phase, "{name}: {json:#}");
            // Two parts of the start-up watch the limit: the one that builds
            // the set, and the one that samples the process.
            let message = json["message"].as_str().unwrap_or_default();
            let sampled = phase == startup && message.contains("exceeds the ceiling of");
            assert!(message.contains("a set t") || sampled, "{name}: {json:#}");
            if let Some(distinct) = distinct {
                assert_eq!(json["statistics"]["distinct"], distinct, "{name}: {json:#}");
                assert_eq!(json["statistics"]["reported_by_tlc"], false, "{name}");
            }
            assert!(
                json["counterexample"].is_null() && json["tlc"].is_null(),
                "{name}"
            );
        }
    }
    Ok(())
}

/// The other commands and `--strategy auto`, whose finite strategies leave
/// this model to Core, report the same stop.
#[test]
fn every_command_stops_at_a_set_over_the_limit() -> Result<(), Box<dyn std::error::Error>> {
    // DFID refuses a module that can print.
    let pure = LARGE
        .replace(", TLC", "")
        .replace("Prints == PrintT(x) /\\ NextNeeds\n", "");
    let assume = pure.replace("====\n", "ASSUME Cardinality(Big) > 0\n====\n");
    for (name, module, config) in [
        ("next", pure.as_str(), "INIT Init\nNEXT NextNeeds\n"),
        ("assume", assume.as_str(), "INIT Init\nNEXT Next\n"),
    ] {
        for args in [
            &["simulate", "--traces", "2", "--depth", "5"][..],
            &["dfid", "--max-level", "6"],
            &["check", "--strategy", "auto"],
        ] {
            let args = [args, &["--max-memory", "512m"]].concat();
            let (exit, json) = check_large(name, module, config, &args)?;
            assert_eq!(exit, Some(5), "{name} {args:?}: {json:#}");
            let verdict = json.get("verdict").or(json.get("result"));
            assert_eq!(
                verdict,
                Some(&"stopped".into()),
                "{name} {args:?}: {json:#}"
            );
        }
    }
    Ok(())
}

/// No option lifts the limit on the number of elements, so a set over it is
/// a refusal; and a definition nothing uses does not end a run.
#[test]
fn an_element_limit_is_a_refusal_and_an_unused_set_is_no_stop()
-> Result<(), Box<dyn std::error::Error>> {
    let built = LARGE.replace("x' = x + 1", "x' = [1..9 -> 1..9] \\cup {<<x>>}");
    for (name, module, exit, verdict) in [
        ("built", built.as_str(), 3, "unsupported"),
        ("unused", LARGE, 0, "success"),
    ] {
        let config = "INIT Init\nNEXT Next\n";
        for memory in ["--max-memory=512m", "--max-memory=none"] {
            let (code, json) = check_large(name, module, config, &["check", memory])?;
            assert_eq!(code, Some(exit), "{name} {memory}: {json:#}");
            assert_eq!(json["verdict"], verdict, "{name} {memory}: {json:#}");
        }
    }
    Ok(())
}

/// The exit code of a `FALSE` constant invariant is TLC's 151, or 5 when the
/// memory limit ends the run first: never that of a state that violates an
/// invariant, nor a refusal.
#[test]
fn a_false_constant_invariant_is_a_model_error_or_a_stop() -> Result<(), Box<dyn std::error::Error>>
{
    let module = "---- MODULE Large ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n\
        S(n) == {f \\in [1..2 -> 1..4097] : f[1] <= n}\nInv == S(4096) \\subseteq S(1)\nEarly == x > 0\n\
        Same == S(4096) = S(4097)\n====\n";
    for (memory, mode) in [
        ("--max-memory=300m", "--compat=tlc"),
        ("--max-memory=1g", "--workers=4"),
    ] {
        let args = ["check", memory, mode];
        // The search finds the value, unless the memory in use stops it.
        let config = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (exit, json) = check_large("constant", module, config, &args)?;
        assert!(json["counterexample"].is_null(), "{args:?}");
        if exit != Some(5) || memory == "--max-memory=1g" {
            assert_eq!(json["verdict"], "model-error", "{args:?}: {json:#}");
            assert_eq!(
                json["message"], "The invariant of Inv is equal to FALSE",
                "{args:?}"
            );
            assert_eq!(exit, Some(151), "{args:?}");
        }
        // It ends before it does: at another invariant, or at a refusal.
        for (config, exits) in [
            ("INVARIANT Early\nINVARIANT Inv\n", &[5, 151][..]),
            ("INVARIANT Early\nINVARIANT Same\n", &[5]),
            ("INVARIANT Same\n", &[5]),
        ] {
            let config = format!("INIT Init\nNEXT Next\n{config}");
            let (exit, json) = check_large("early", module, &config, &args)?;
            assert!(
                exit.is_some_and(|exit| exits.contains(&exit)),
                "{config} {args:?}: {json:#}"
            );
            assert!(json["counterexample"].is_null(), "{args:?}");
        }
        // Without a constant invariant the state is reported.
        let config = "INIT Init\nNEXT Next\nINVARIANT Early\n";
        let (exit, json) = check_large("state", module, config, &args)?;
        assert_eq!(exit, Some(12), "{args:?}: {json:#}");
    }
    Ok(())
}

/// The evaluation at start-up ends at the limit, with every strategy and for
/// each way to build a large value (#2599). Each of these takes over 1 GiB.
#[cfg(target_os = "linux")]
#[test]
fn the_evaluation_at_start_up_stays_within_the_limit() -> Result<(), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-startup-memory-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let values = [
        ("subset", r"SUBSET (1..23) # {}"),
        (
            "union",
            r"Cardinality(UNION {[1..8 -> 1..8], {<<>>}}) = 16777217",
        ),
        (
            "sequence",
            r"Len([k \in 1..20000000 |-> <<k, k>>]) = 20000000",
        ),
        (
            "function",
            r"LET F == [k \in 1..300 |-> {<<k, i>> : i \in 1..100000}] IN F = [F EXCEPT ![1] = {}]",
        ),
    ];
    let runs: [&[&str]; 4] = [
        &["--workers=1"],
        &["--compat=tlc"],
        &["--strategy", "symbolic"],
        &["--strategy", "auto"],
    ];
    for (name, value) in values {
        std::fs::write(
            folder.join("Big.tla"),
            format!(
                "---- MODULE Big ----\nEXTENDS Integers, FiniteSets, Sequences\nVARIABLE x\n\
                 Big == {value}\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n"
            ),
        )?;
        std::fs::write(
            folder.join("Big.cfg"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Big\n",
        )?;
        for run in runs {
            let mut child = Command::new(env!("CARGO_BIN_EXE_dive"))
                .current_dir(&folder)
                .env_remove("DIVE_COMPAT")
                .args(["check", "Big.tla", "--max-memory=400m"])
                .args(run)
                .stdout(std::fs::File::create(folder.join("out"))?)
                .stderr(std::process::Stdio::null())
                .spawn()?;
            let status = std::path::PathBuf::from(format!("/proc/{}/status", child.id()));
            let mut peak = 0_u64;
            let exit = loop {
                if let Some(exit) = child.try_wait()? {
                    break exit;
                }
                let seen = std::fs::read_to_string(&status).unwrap_or_default();
                let kib = seen
                    .lines()
                    .find_map(|line| line.strip_prefix("VmHWM:"))
                    .and_then(|line| line.split_whitespace().next())
                    .and_then(|kib| kib.parse().ok());
                peak = peak.max(kib.unwrap_or(0));
                std::thread::sleep(std::time::Duration::from_millis(5));
            };
            let out = std::fs::read_to_string(folder.join("out"))?;
            let case = format!("{name} {run:?}, peak {peak} KiB: {out}");
            assert_eq!(exit.code(), Some(5), "{case}");
            assert!(peak < 700 << 10, "{name} {run:?}: peak {peak} KiB");
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
    Ok(())
}
