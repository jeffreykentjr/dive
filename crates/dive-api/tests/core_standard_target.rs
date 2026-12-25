//! `H <- Len` gives `H` the built-in operator although `Len` has a
//! module-scoped entry (#2213). The invariant holds the values pinned TLC
//! computes.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

#[test]
fn a_substitution_names_the_builtin_operator() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
        "../../conformance/corpus/substitution-standard-target/specifications/SubstitutedStandard/SubstitutedStandard.tla",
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
