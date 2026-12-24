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
            "Next == x' = 1 - x\nRECURSIVE P\nP == []<>(x = 1) /\\ P",
            "PROPERTY P\n",
        ),
        (
            "Next == x' = 1 - x\nQ == TRUE\nP == []<>(x = 1) /\\ Q",
            "PROPERTY P\nCONSTANT Q <- P\n",
        ),
        (
            "Next == x' = 1 - x\nRECURSIVE P, Q\nQ == []<>(x = 1) /\\ P\nP == Q",
            "PROPERTY P\n",
        ),
        ("Next == LET RECURSIVE R\n R == x' = 1 - x \\/ R\n IN R", ""),
        (
            "Next == LET RECURSIVE R\n R == R\n IN x' = x /\\ UNCHANGED R",
            "",
        ),
        ("Next == LET RECURSIVE R\n R == R\n IN R' = 1", ""),
    ];
    let dir = std::env::temp_dir().join(format!("dive-selfaction-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    for (body, cfg) in cases {
        let report = checked("nesting", &body, cfg);
        assert!(report.starts_with("\"success\""), "{body}: {report}");
    }
}

/// A subscript that uses itself is refused, as TLC overflows its stack.
#[test]
fn a_self_referential_subscript_is_refused() {
    let report = checked(
        "subscript",
        "RECURSIVE W\nW == W\nSpec == Init /\\ [][Next]_W",
        "SPECIFICATION Spec\n",
    );
    assert!(report.starts_with("\"unsupported\""), "{report}");
}
