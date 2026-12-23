//! A cfg substitution that makes a definition call itself (#2139).
#![allow(clippy::expect_used, reason = "test fixtures")]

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
