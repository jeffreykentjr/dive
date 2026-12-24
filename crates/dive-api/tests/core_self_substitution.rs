//! A cfg substitution that makes a definition call itself (#2139).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::fmt::Write as _;
use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

#[test]
fn a_self_referential_substitution_is_a_recursive_operator() {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/substitution-recursion/specifications");
    let guarded = corpus.join("GuardedSelfReference/GuardedSelfReference.tla");
    // Never terminates, so TLC overflows its stack; Core stops at its limit.
    let dir = std::env::temp_dir().join(format!("dive-selfsub-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let unbounded = dir.join("Unbounded.tla");
    std::fs::write(
        &unbounded,
        "---- MODULE Unbounded ----\nEXTENDS Naturals\nVARIABLE x\nOp == 1\nB == Op + 1\nInit == x = 0\nNext == x < Op /\\ x' = x + 1\n====\n",
    )
    .expect("spec");
    std::fs::write(
        unbounded.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Op <- B\n",
    )
    .expect("config");
    for (file, verdict) in [(guarded, "success"), (unbounded, "unsupported")] {
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], verdict, "{}", file.display());
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// Self-references that reach action splitting and `UNCHANGED`, on which
/// TLC overflows its stack: each is a named refusal, not an abort.
#[test]
fn an_unbounded_self_reference_in_an_action_is_refused() {
    let cases = [
        ("RECURSIVE Step\nStep == x' = 1 \\/ Step\nNext == Step", ""),
        (
            "Op == FALSE\nB == x' = 1 - x \\/ Op\nNext == B",
            "CONSTANT Op <- B\n",
        ),
        (
            "Op == x\nW == Op\nNext == x' = 1 - x /\\ UNCHANGED Op",
            "CONSTANT Op <- W\n",
        ),
        (
            "Op == x\nW == <<Op>>\nNext == x' = 1 - x /\\ UNCHANGED Op",
            "CONSTANT Op <- W\n",
        ),
        (
            "Op == x\nW == Op\nNext == Op' = 1 - x",
            "CONSTANT Op <- W\n",
        ),
        (
            "Next == x' = 1 - x\nRECURSIVE P\nP == []<>(x = 1) /\\\\ P",
            "PROPERTY P\n",
        ),
        (
            "Next == x' = 1 - x\nQ == TRUE\nP == []<>(x = 1) /\\\\ Q",
            "PROPERTY P\nCONSTANT Q <- P\n",
        ),
        (
            "Next == x' = 1 - x\nRECURSIVE P, Q\nQ == []<>(x = 1) /\\\\ P\nP == Q",
            "PROPERTY P\n",
        ),
        (
            "Next == LET RECURSIVE R\n R == x' = 1 - x \\\\/ R\n IN R",
            "",
        ),
        (
            "Next == LET RECURSIVE R\n R == R\n IN x' = x /\\\\ UNCHANGED R",
            "",
        ),
        ("Next == LET RECURSIVE R\n R == R\n IN R' = 1", ""),
    ];
    let dir = std::env::temp_dir().join(format!("dive-selfaction-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    for (number, (body, cfg)) in cases.iter().enumerate() {
        let file = dir.join(format!("M{number}.tla"));
        std::fs::write(
            &file,
            format!("---- MODULE M{number} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n{body}\n====\n"),
        )
        .expect("spec");
        std::fs::write(
            file.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\n{cfg}"),
        )
        .expect("config");
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], "unsupported", "{body}: {report}");
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// Only a definition inside itself is bounded: a long chain of distinct
/// actions splits.
#[test]
fn a_long_chain_of_actions_is_checked() {
    let mut chain = String::new();
    for i in 1..=300 {
        writeln!(chain, "A{i} == FALSE \\/ A{}", i - 1).expect("write to a string");
    }
    let dir = std::env::temp_dir().join(format!("dive-chain-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("Chain.tla");
    std::fs::write(
        &file,
        format!("---- MODULE Chain ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nA0 == x' = 1 - x\n{chain}====\n"),
    )
    .expect("spec");
    std::fs::write(file.with_extension("cfg"), "INIT Init\nNEXT A300\n").expect("config");
    let report = check_file(&CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.clone(),
        ..CheckRequest::default()
    })
    .expect("check")
    .to_json();
    assert_eq!(report["verdict"], "success", "{report}");
    assert_eq!(report["statistics"]["distinct"], 2, "{report}");
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// A `LET RECURSIVE` value whose guard stops it is checked as TLC checks it.
#[test]
fn a_guarded_recursive_let_value_is_checked() {
    let dir = std::env::temp_dir().join(format!("dive-letguard-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("LetGuard.tla");
    std::fs::write(
        &file,
        "---- MODULE LetGuard ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == LET RECURSIVE R\n R == x < 0 /\\ R\n IN x' = 1 - x \\/ R\n====\n",
    )
    .expect("spec");
    std::fs::write(file.with_extension("cfg"), "INIT Init\nNEXT Next\n").expect("config");
    let report = check_file(&CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.clone(),
        ..CheckRequest::default()
    })
    .expect("check")
    .to_json();
    assert_eq!(report["verdict"], "success", "{report}");
    assert_eq!(report["statistics"]["distinct"], 2, "{report}");
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}
