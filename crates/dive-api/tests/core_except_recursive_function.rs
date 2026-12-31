//! `EXCEPT` of a recursive function changes entries of the function. The
//! recursion in its definition still reads the function as defined.
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};

fn exit(tag: &str, claim: &str, property: bool, compat_tlc: bool) -> i32 {
    let dir = std::env::temp_dir().join(format!("dive-except-rec-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(
        &file,
        format!(
            r"---- MODULE M ----
EXTENDS Integers
VARIABLE x
fac[n \in Nat] == IF n = 0 THEN 1 ELSE n * fac[n - 1]
fin[n \in 0..5] == IF n = 0 THEN 1 ELSE n * fin[n - 1]
pair[n \in Nat] == IF n = 0 THEN <<1, 1>> ELSE <<pair[n - 1][1] + 1, pair[n - 1][2] * 2>>
Table == [k \in 0..4 |-> [fac EXCEPT ![2] = 10][k]]
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Claim == {claim}
===="
        ),
    )
    .expect("module");
    let config = file.with_extension("cfg");
    let kind = if property { "PROPERTY" } else { "INVARIANT" };
    std::fs::write(
        &config,
        format!("SPECIFICATION Spec\n{kind} Claim\nCHECK_DEADLOCK FALSE\n"),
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
    report.exit_code_for(ExitConvention::Tlc).into()
}

/// An application of an updated function and its value.
const VALUES: &[(&str, i64)] = &[
    ("[fac EXCEPT ![2] = 10][3]", 6),
    ("[fac EXCEPT ![2] = 10][2]", 10),
    ("[fac EXCEPT ![2] = @ + 10, ![4] = @ + 1][4]", 25),
    ("[[fac EXCEPT ![2] = 10] EXCEPT ![3] = @ + 1][4]", 24),
    ("[fin EXCEPT ![2] = 10][3]", 6),
    ("[fin EXCEPT ![0] = 7][5]", 120),
    ("[pair EXCEPT ![1][1] = 50][2][1]", 3),
    ("[pair EXCEPT ![1][1] = 50][1][2]", 2),
    (
        "(LET f == [n \\in Nat |-> fac[n]] IN [f EXCEPT ![2] = 10][3])",
        6,
    ),
];

#[test]
fn the_recursion_reads_the_function_as_defined() {
    for (i, (value, k)) in VALUES.iter().enumerate() {
        for compat in [false, true] {
            let run = |form: &str, claim: String, property| {
                exit(&format!("{i}{form}{compat}"), &claim, property, compat)
            };
            let is = format!("{value} = {k}");
            assert_eq!(run("a", is.clone(), false), 0, "{is}");
            assert_eq!(run("b", format!("~({is})"), false), 151, "~({is})");
            let often = format!("[]<>(x = 1 /\\ {is})");
            assert_eq!(run("c", often.clone(), true), 0, "{often}");
            let never = format!("[]<>(x = 1 /\\ ~({is}))");
            assert_eq!(run("d", never.clone(), true), 13, "{never}");
        }
    }
}

/// A table computed at start-up from an updated function, read in a step.
#[test]
fn a_table_of_an_updated_function_has_the_right_entries() {
    for compat in [false, true] {
        for (i, (truth, code)) in [("", 0), ("~", 12)].into_iter().enumerate() {
            let claim = format!("x = 1 => ENABLED (x' = 5 /\\ {truth}(Table[3] = 6))");
            assert_eq!(
                exit(&format!("t{i}{compat}"), &claim, false, compat),
                code,
                "{claim}"
            );
        }
    }
}
