//! A cfg substitution that makes a definition call itself (#2139).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

#[test]
fn a_self_referential_substitution_is_a_recursive_operator() {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/substitution-recursion/specifications");
    for (name, verdict) in [
        ("GuardedSelfReference", "success"),
        ("UnboundedSelfReference", "unsupported"),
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
            assert_eq!(report["verdict"], verdict, "{name}");
        }
    }
}
