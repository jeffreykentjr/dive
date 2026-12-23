//! `IsFiniteSet` of a value that is not a set or function is TLC's evaluation
//! error (#2127), not success.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, ExitConvention, check_file};

#[test]
fn is_finite_set_of_a_scalar_is_an_evaluation_error() {
    let dir = std::env::temp_dir().join(format!("dive-isfinite-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("Finite.tla");
    let cfg = file.with_extension("cfg");
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m = m\n",
    )
    .expect("config");
    for (argument, scalar) in [
        ("x", true),
        ("x = 0", true),
        (r#"IF x = 0 THEN "a" ELSE "b""#, true),
        ("IF x = 0 THEN m ELSE x", true),
        ("<<x>>", false),
        ("[a |-> x]", false),
        (r"[i \in {1, 2} |-> x]", false),
        ("{x}", false),
    ] {
        std::fs::write(
            &file,
            format!(
                "---- MODULE Finite ----\nEXTENDS Integers, FiniteSets\nCONSTANT m\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == IsFiniteSet({argument})\n====\n"
            ),
        )
        .expect("spec");
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(cfg.clone()),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check");
            let (verdict, exit) = if scalar {
                ("evaluation-error", 75)
            } else {
                ("success", 0)
            };
            assert_eq!(report.to_json()["verdict"], verdict, "{argument}");
            assert_eq!(
                report.exit_code_for(ExitConvention::Tlc),
                exit,
                "{argument}"
            );
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}
