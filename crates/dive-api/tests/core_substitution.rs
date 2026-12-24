//! A global cfg entry wins over a module-scoped one (#2138), with the counts
//! pinned TLC gives.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

#[test]
fn a_global_entry_wins_over_a_module_scoped_one() {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/substitution-precedence/specifications");
    for (name, distinct) in [
        ("StandardOperator", 8),
        ("StandardSet", 2),
        ("ValueOverScoped", 3),
        ("ScopedSetSubstitution", 2),
        ("ScopedSetValue", 2),
        ("InstanceCopyGlobal", 51),
        ("InstanceCopyScoped", 53),
        ("CopyScopedValue", 55),
        ("CopyTwoScoped", 22),
    ] {
        let file = corpus.join(name).join(format!("{name}.tla"));
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], "success", "{name}");
            assert_eq!(report["statistics"]["distinct"], distinct, "{name}");
        }
    }
    // The root reads the global value and the copy its own substitution.
    let file = corpus.join("CopyOwnSubstitution/CopyOwnSubstitution.tla");
    for compat_tlc in [false, true] {
        let report = check_file(&CheckRequest {
            config: Some(file.with_extension("cfg")),
            file: file.clone(),
            compat_tlc,
            ..CheckRequest::default()
        })
        .expect("check")
        .to_json();
        assert_eq!(report["verdict"], "invariant-violation");
    }
}

#[test]
fn a_scoped_entry_reaches_uses_through_a_local_instance() {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/substitution-precedence/specifications");
    for name in ["LocalInstanceRoot", "LocalInstanceMiddle"] {
        let file = corpus.join(name).join(format!("{name}.tla"));
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], "success", "{name}");
            assert_eq!(report["statistics"]["distinct"], 8, "{name}");
        }
    }
}

/// A global entry reaches the root's definition however it is referred to:
/// applied, passed as an operator, or named in `WITH` (#2178). The invariant
/// holds the values pinned TLC computes.
#[test]
fn a_global_entry_reaches_passed_operators() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
        "../../conformance/corpus/substitution-precedence/specifications/ArgumentCopyGlobal/ArgumentCopyGlobal.tla",
    );
    for compat_tlc in [false, true] {
        let report = check_file(&CheckRequest {
            config: Some(file.with_extension("cfg")),
            file: file.clone(),
            compat_tlc,
            ..CheckRequest::default()
        })
        .expect("check")
        .to_json();
        assert_eq!(report["verdict"], "success");
    }
}

/// TLC looks a name up once: `H <- B` gives `H` the body of `B`, and the
/// module-scoped `B <- E` applies where `B` itself is used (#2185).
#[test]
fn a_substitution_takes_the_body_of_a_configured_target() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
        "../../conformance/corpus/substitution-precedence/specifications/ChainedSubstitution/ChainedSubstitution.tla",
    );
    for compat_tlc in [false, true] {
        let report = check_file(&CheckRequest {
            config: Some(file.with_extension("cfg")),
            file: file.clone(),
            compat_tlc,
            ..CheckRequest::default()
        })
        .expect("check")
        .to_json();
        assert_eq!(report["verdict"], "success");
        assert_eq!(report["statistics"]["distinct"], 52);
    }
}
