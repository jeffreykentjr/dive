//! A time limit or a cancellation stops the evaluation of a question about
//! constants at start-up (#2598).

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use dive_api::{BudgetSetting, CheckRequest, check_file, exit};

/// Billions of steps: no test finishes it.
const SLOW: &str = "\\A a \\in 1..60000 : \\A b \\in 1..60000 : a + b > 0";

/// Where the question stands: the module's text and the configuration's end.
fn models() -> Vec<(&'static str, String, &'static str)> {
    let next = "Next == x < 2 /\\ x' = x + 1\n";
    let spec = "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == <>(x = 2)\n";
    vec![
        (
            "invariant",
            format!("{next}Inv == {SLOW}\n"),
            "INVARIANT Inv\n",
        ),
        ("assumption", format!("{next}ASSUME {SLOW}\n"), ""),
        (
            "guard",
            format!("Guard == {SLOW}\nNext == Guard /\\ x < 2 /\\ x' = x + 1\n"),
            "",
        ),
        (
            "inline guard",
            format!("Next == ({SLOW}) /\\ x < 2 /\\ x' = x + 1\n"),
            "",
        ),
        // A recursion without a quantifier, in the binder's evaluator.
        (
            "printing recursion",
            format!(
                "{next}RECURSIVE F(_)\nF(n) == IF n < 2 THEN n ELSE F(n - 1) + F(n - 2)\nInv == PrintT(\"asked\") /\\ F(60) > 0\n"
            ),
            "INVARIANT Inv\n",
        ),
        (
            "recursive function",
            format!(
                "{next}f[n \\in 0..60] == IF n < 2 THEN n ELSE f[n - 1] + f[n - 2]\nInv == f[60] > 0\n"
            ),
            "INVARIANT Inv\n",
        ),
        // The binder evaluates a definition that prints.
        (
            "printing invariant",
            format!("{next}Inv == PrintT(\"asked\") /\\ {SLOW}\n"),
            "INVARIANT Inv\n",
        ),
        (
            "printing assumption",
            format!("{next}ASSUME PrintT(\"asked\") /\\ {SLOW}\n"),
            "",
        ),
        (
            "invariant beside a temporal property",
            format!("{next}{spec}Inv == {SLOW}\n"),
            "INVARIANT Inv\nPROPERTY Live\n",
        ),
        (
            "constant in a temporal property",
            format!("{next}Big == {SLOW}\nP == <>(Big /\\ x = 2)\n"),
            "PROPERTY P\n",
        ),
    ]
}

#[test]
fn a_stop_ends_the_evaluation_of_a_constant_question() -> Result<(), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-startup-stop-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let file = folder.join("Slow.tla");
    for (name, body, roles) in models() {
        std::fs::write(
            &file,
            format!(
                "---- MODULE Slow ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n{body}====\n"
            ),
        )?;
        std::fs::write(
            file.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{roles}"),
        )?;
        for compat_tlc in [false, true] {
            for (workers, canceled) in [(1, false), (4, false), (1, true), (4, true)] {
                let case = format!("{name}, compat {compat_tlc}, {workers}, canceled {canceled}");
                let cancel = Arc::new(AtomicBool::new(false));
                let time_limit = if canceled {
                    BudgetSetting::Unlimited
                } else {
                    BudgetSetting::Explicit(Duration::from_millis(300))
                };
                let request = CheckRequest {
                    file: file.clone(),
                    workers: Some(workers),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    time_limit,
                    max_memory: BudgetSetting::Unlimited,
                    cancel: Some(Arc::clone(&cancel)),
                    ..CheckRequest::default()
                };
                let report = std::thread::scope(|scope| {
                    if canceled {
                        scope.spawn(|| {
                            std::thread::sleep(Duration::from_millis(300));
                            cancel.store(true, Ordering::Relaxed);
                        });
                    }
                    check_file(&request)
                })?;
                let json = report.to_json();
                assert_eq!(json["verdict"], "stopped", "{case}: {json}");
                assert_eq!(report.exit_code(), exit::STOPPED, "{case}");
                assert_eq!(
                    json["stopped"]["resource"],
                    if canceled { "canceled" } else { "time" },
                    "{case}: {json}"
                );
                if name != "inline guard" {
                    assert_eq!(json["stopped"]["phase"], "check-startup", "{case}: {json}");
                    assert!(json["statistics"].is_null(), "{case}: {json}");
                }
                assert!(
                    json["stopped"]["elapsed_ms"]
                        .as_u64()
                        .is_some_and(|ms| ms < 20_000),
                    "{case}: {json}"
                );
                if name.starts_with("printing") {
                    assert_eq!(
                        json["output"],
                        serde_json::json!(["\"asked\""]),
                        "{case}: {json}"
                    );
                }
                assert_eq!(
                    json["check_kind"],
                    if name.contains("temporal") {
                        "temporal"
                    } else {
                        "safety"
                    },
                    "{case}: {json}"
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
    Ok(())
}
