//! Cfg entries are resolved as pinned TLC resolves them (#2216, #2221): a
//! definition takes the first entry down its body, and a substitution takes
//! what TLC's table of names holds for its right-hand side.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

#[test]
fn entries_resolve_as_tlc_resolves_them() {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/substitution-resolution/specifications");
    for (name, verdict) in [
        ("NestedValue", "success"),
        ("NestedSubstitution", "success"),
        ("NestedValueOverLeaf", "success"),
        ("NestedSubstitutionOverLeaf", "success"),
        ("ScopedValueOnNat", "invariant-violation"),
        ("ScopedSubstitutionOnNat", "invariant-violation"),
        ("ScopedLeftSide", "invariant-violation"),
        ("LocalNaturals", "invariant-violation"),
        ("UnusedCopyValue", "invariant-violation"),
        ("UnusedCopySubstitution", "invariant-violation"),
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
