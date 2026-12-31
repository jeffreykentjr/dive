//! An operator with an effect (`TLCSet`, `RandomElement`) in an expression
//! beside an equality TLA+ leaves unspecified happens exactly once, or the
//! check is refused (ADR 0172). A register that misses the effect, or has it
//! twice, would let a violated invariant pass.
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

/// The verdict on the invariant `inv`, and its message. `a` is a typed model
/// value.
fn check(inv: &str) -> (String, String) {
    static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let call = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("dive-effects-once-{}-{call}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(
        &file,
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC\nCONSTANT a\nVARIABLE x\n\
             RECURSIVE Rec(_)\n\
             Rec(n) == IF n = 0 THEN IF TLCSet(1, TLCGet(1) + 1) THEN {{}} ELSE {{}} ELSE Rec(n - 1)\n\
             Init == x = 0\nNext == x < 1 /\\ x' = x + 1\nInv == {inv}\n====\n"
        ),
    )
    .expect("spec");
    let config = file.with_extension("cfg");
    std::fs::write(
        &config,
        "CONSTANT a = A_1\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    let report = check_file(&CheckRequest {
        file,
        config: Some(config),
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    })
    .expect("check runs")
    .to_json();
    let _ = std::fs::remove_dir_all(&dir);
    let text = |v: &Value| v.as_str().unwrap_or_default().to_owned();
    (text(&report["verdict"]), report.to_string())
}

/// `claim` between a reset of register 1 and a test that it was raised
/// `count` times.
fn counted(claim: &str, count: u32) -> String {
    format!("(TLCSet(1, 0) /\\ ({claim}) \\in BOOLEAN /\\ TLCGet(1) = {count})")
}

fn raising(set: &str) -> String {
    format!("(IF TLCSet(1, TLCGet(1) + 1) THEN {set} ELSE {{}})")
}

#[test]
fn the_set_of_a_membership_test_is_evaluated_once() {
    for claim in [
        format!(r"{{TRUE, 1}} \in {}", raising("{}")),
        format!(r"{{TRUE, 1}} \notin {}", raising("{}")),
        format!(r"{{a, 1}} \in {}", raising("{}")),
        format!(r"{{a, 1}} \notin {}", raising("{}")),
        format!(r"{{TRUE, 1}} \in {}", raising("{{}} \\cup {{3, 4}}")),
        r"{TRUE, 1} \in Rec(1)".to_owned(),
    ] {
        let (verdict, report) = check(&counted(&claim, 1));
        assert_eq!(verdict, "success", "{claim}: {report}");
        // dive refuses a run with a register that does not end in success.
        for wrong in [
            format!("~{}", counted(&claim, 1)),
            counted(&claim, 0),
            counted(&claim, 2),
        ] {
            let (verdict, report) = check(&wrong);
            assert_eq!(verdict, "unsupported", "{wrong}: {report}");
        }
    }
}

/// Wherever the set of an effect stands, no wrong count passes.
#[test]
fn an_effect_beside_an_open_equality_never_gives_a_wrong_count() {
    for claim in [
        format!("Cardinality({}) > 0", raising("{TRUE, 1}")),
        format!("Cardinality({}) = 2", raising("{a, 1}")),
        format!("{{TRUE, 1}} = {}", raising("{TRUE}")),
        format!("{} # {{TRUE, \"s\"}}", raising("{1, 2}")),
        format!("{{TRUE, 1}} \\subseteq {}", raising("{TRUE, 2}")),
        format!("{{TRUE, 1}} \\in {}", raising("{{TRUE, 2}}")),
        format!(
            "{{TRUE, 1}} \\in {} \\cup {{{{2}}}}",
            raising("{{TRUE, 1}}")
        ),
        format!("{{TRUE, 1}} \\in {{{}, TRUE}}", raising("{TRUE, 1}")),
        format!("\\E y \\in {} : y = {{TRUE, 1}}", raising("{{TRUE, 1}}")),
        format!(
            "LET s == {} IN TRUE \\in s /\\ Cardinality(s) > 1",
            raising("{TRUE, 1}")
        ),
    ] {
        for wrong in [
            format!("~{}", counted(&claim, 1)),
            counted(&claim, 0),
            counted(&claim, 2),
        ] {
            let (verdict, report) = check(&wrong);
            assert_eq!(verdict, "unsupported", "{wrong}: {report}");
        }
    }
}

/// Whether TLC reaches an operand after an open one is not known.
#[test]
fn an_effect_after_an_open_operand_is_refused_by_name() {
    for (op, effect) in [
        ("TLC!TLCSet", "TLCSet(1, 1)"),
        ("TLC!PrintT", "PrintT(x)"),
        ("TLC!RandomElement", "RandomElement({TRUE})"),
    ] {
        for claim in [
            format!("({{TRUE, 1}} = {{TRUE}}) \\/ {effect}"),
            format!("({{TRUE, 1}} # {{TRUE}}) => {effect}"),
        ] {
            let (verdict, report) = check(&claim);
            assert_eq!(verdict, "unsupported", "{claim}: {report}");
            assert!(report.contains(op), "{claim}: {report}");
        }
        // The body has the effect for one value and is open for the other. TLC
        // stops at the open one.
        let claim = format!("\\E y \\in {{1, 2}} : IF y = 1 THEN 1 = TRUE ELSE {effect}");
        for claim in [format!("~({claim})"), claim] {
            let (verdict, report) = check(&claim);
            assert!(
                ["unsupported", "evaluation-error"].contains(&verdict.as_str()),
                "{claim}: {report}"
            );
        }
    }
    // Reading a register changes nothing.
    let (verdict, report) = check("TLCSet(1, 7) /\\ (({TRUE, 1} = {TRUE}) \\/ TLCGet(1) = 7)");
    assert_eq!(verdict, "success", "{report}");
}
