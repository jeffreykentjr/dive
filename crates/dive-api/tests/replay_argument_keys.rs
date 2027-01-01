//! A violated claim about a function read or updated at an argument of another
//! kind than its keys is reported with a confirmed counterexample, and the
//! claim it negates passes (#2929, #2933, #3020).
//!
//! Each claim holds whether or not the two values are equal, which TLA+ leaves
//! open (D-062). Pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0, stops with exit 76 for each of them and its negation.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::Value;

/// Checks `claim` in the second of two states.
fn run(tag: &str, claim: &str, compat_tlc: bool) -> (i32, Value) {
    let dir = std::env::temp_dir().join(format!("dive-replay-keys-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(
        &file,
        format!(
            r"---- MODULE M ----
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == x = 1 => ({claim})
===="
        ),
    )
    .expect("module");
    let config = file.with_extension("cfg");
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    let request = CheckRequest {
        config: Some(config),
        file,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    (
        report.exit_code_for(ExitConvention::Tlc).into(),
        report.to_json(),
    )
}

#[test]
fn a_violation_at_a_key_of_another_kind_is_confirmed() {
    for (i, claim) in [
        r"(1 = {}) => ([[z \in {1} |-> 4] EXCEPT ![{}] = 5][1] = 5)",
        r"(1 = {}) => ([[z \in {1} |-> 4] EXCEPT ![1] = 5][{}] = 5)",
        r#"(1 = "a") => (((1 :> 4) @@ (9 :> 5))["a"] = 4)"#,
        r#"[[e \in {<<1, 2>>, <<"a", 3>>} |-> 1] EXCEPT ![<<1, 2>>] = 5][<<"a", 3>>] = 1"#,
        r#"[SetToBag({1, "a"}) EXCEPT !["a"] = 5] = [e \in {1, "a"} |-> IF e = "a" THEN 5 ELSE 1]"#,
        r#"[[e \in {[k |-> 1, m |-> 1], [k |-> "a", m |-> 2]} |-> 1] EXCEPT ![<<9, 9, 9>>] = 5] = [e \in {[k |-> 1, m |-> 1], [k |-> "a", m |-> 2]} |-> 1]"#,
        r#"[("a" :> 4) EXCEPT ![1] = 4]["a"] = 4"#,
        r#""a" \in DOMAIN [("a" :> 4) EXCEPT ![1] = 5]"#,
        r#""a" \in DOMAIN [[z \in {"a"} |-> 4] EXCEPT ![1] = 5]"#,
        r#"[SetToBag({"a"}) EXCEPT ![1] = 5]["a"] > 0"#,
        r#"[(<<"a", 2>> :> 4) EXCEPT ![<<2, "a">>] = 4][<<"a", 2>>] = 4"#,
        r#"[SetToBag({<<"a", 2>>, <<1, 1>>}) EXCEPT ![<<1, 2>>] = 5][<<1, 1>>] = 1"#,
        "[[a |-> 4] EXCEPT ![1] = 4].a = 4",
    ]
    .into_iter()
    .enumerate()
    {
        let (exit, json) = run(&format!("{i}t"), claim, false);
        assert_eq!(exit, 0, "{claim}: {json}");
        let (exit, json) = run(&format!("{i}f"), &format!("~({claim})"), false);
        assert_eq!(exit, 12, "~({claim}): {json}");
        let word = &json["counterexample"];
        assert_eq!(word["length"], 2, "~({claim}): {json}");
        assert_eq!(word["validation"], "valid", "~({claim}): {json}");
        for claim in [claim.to_owned(), format!("~({claim})")] {
            let (exit, json) = run(&format!("{i}c"), &claim, true);
            // TLC's error, or a refusal by name.
            assert!(matches!(exit, 3 | 76), "{claim}: {exit} {json}");
        }
    }
}

/// Two names that share a bound, applied to a pair under `ENABLED` (#2936,
/// #2941). TLC reports the first violation with exit 12 and stops with exit 76
/// at the updated function, whose values are actions.
#[test]
fn an_action_of_two_arguments_with_one_bound_is_confirmed() {
    for (tag, action, tlc) in [
        ("b0", r"[j, k \in {0} |-> k = 0][0, 0] /\ x' = 1 - x", 12),
        (
            "b1",
            r"[j, k \in 0..1 |-> k = j + 1][0, 1] /\ x' = 1 - x",
            12,
        ),
        (
            "b2",
            r"[[i, j \in 1..2 |-> x' = (i * j) % 3] EXCEPT ![1, 2] = x' = 2][1, 1] /\ x' \in 0..2",
            76,
        ),
    ] {
        for (compat, expected) in [(false, 12), (true, tlc)] {
            let claim = format!("~ENABLED ({action})");
            let (exit, json) = run(&format!("{tag}{compat}"), &claim, compat);
            assert_eq!(exit, expected, "{claim}, {compat}: {json}");
            if expected == 12 {
                let word = &json["counterexample"];
                assert_eq!(word["validation"], "valid", "{claim}, {compat}: {json}");
            }
        }
        let (exit, json) = run(&format!("{tag}e"), &format!("ENABLED ({action})"), false);
        assert_eq!(exit, 0, "ENABLED ({action}): {json}");
    }
}
