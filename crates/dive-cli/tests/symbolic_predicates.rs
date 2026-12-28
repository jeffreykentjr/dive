//! `--init` and `--next` on the command line (#2094), through the strategies,
//! the Core run `auto` falls back to, and `validate-trace`.

use std::path::Path;
use std::process::{Command, Output};

const MODULE: &str = r"---- MODULE Roles ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..9
Small == x < 8
Init == x = 0
Next == x < 3 /\ x' = x + 1
Step == x < 8 /\ x' = x + 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Reaches == <>(x = 3)
====
";

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Small\n\
                      CHECK_DEADLOCK FALSE\n";

fn dive(folder: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .args(args)
        .current_dir(folder)
        .env_remove("DIVE_COMPAT")
        .output()
}

fn text(done: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&done.stdout),
        String::from_utf8_lossy(&done.stderr)
    )
}

#[test]
fn every_route_reads_the_named_predicates() -> std::io::Result<()> {
    let folder = std::env::temp_dir().join(format!("dive-cli-predicates-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    std::fs::write(folder.join("Roles.tla"), MODULE)?;
    std::fs::write(folder.join("Roles.cfg"), CONFIG)?;
    let routes: [&[&str]; 6] = [
        &["--strategy", "symbolic", "--type-invariant", "TypeOK"],
        &["--strategy", "compiled", "--type-invariant", "TypeOK"],
        &[
            "--strategy",
            "auto",
            "--output",
            "json",
            "--type-invariant",
            "TypeOK",
        ],
        // Without a layout invariant `auto` may run Core, and for a text
        // report it does.
        &["--strategy", "auto", "--output", "json"],
        &["--strategy", "auto"],
        &[],
    ];
    for route in routes {
        let mut args = vec!["check", "Roles.tla"];
        args.extend(route);
        let done = dive(&folder, &args)?;
        assert_eq!(done.status.code(), Some(0), "{route:?}: {}", text(&done));
        for named in [&["--next", "Step"][..], &["--next=Step"]] {
            // Core takes a value only as the next argument.
            if route.is_empty() && named.len() == 1 {
                continue;
            }
            let mut args = args.clone();
            args.extend(named);
            let done = dive(&folder, &args)?;
            assert_eq!(done.status.code(), Some(12), "{args:?}: {}", text(&done));
        }
    }
    let done = dive(
        &folder,
        &[
            "check",
            "Roles.tla",
            "--strategy",
            "symbolic",
            "--type-invariant",
            "TypeOK",
            "--next",
            "Step",
            "--trace",
            "trace.json",
        ],
    )?;
    assert_eq!(done.status.code(), Some(12), "{}", text(&done));
    let validate = ["validate-trace", "Roles.tla", "--trace", "trace.json"];
    let done = dive(&folder, &[&validate[..], &["--next", "Step"]].concat())?;
    assert_eq!(done.status.code(), Some(0), "{}", text(&done));
    let done = dive(&folder, &validate)?;
    assert_ne!(done.status.code(), Some(0), "{}", text(&done));
    // Fairness is not dropped from under a property.
    std::fs::write(
        folder.join("Roles.cfg"),
        "SPECIFICATION Spec\nPROPERTY Reaches\n",
    )?;
    let named = ["--init", "Init", "--next", "Next"];
    for route in routes {
        let args = [&["check", "Roles.tla"][..], route, &named].concat();
        let done = dive(&folder, &args)?;
        assert_eq!(done.status.code(), Some(3), "{args:?}: {}", text(&done));
        assert!(text(&done).contains("fairness"), "{}", text(&done));
    }
    let done = dive(&folder, &[&validate[..], &named].concat())?;
    assert_ne!(done.status.code(), Some(0), "{}", text(&done));
    assert!(text(&done).contains("fairness"), "{}", text(&done));
    std::fs::remove_dir_all(&folder)
}
