//! A module-scoped value on a definition survives a substitution that also
//! targets it, on every route.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::symbolic::{self, Json, Row, Strategy};
use dive_api::{CheckRequest, check_file};

#[test]
fn a_scoped_value_on_a_substitution_target_is_read() {
    for name in [
        "LiteralTargetConstant",
        "LiteralTargetDefinition",
        "StringTargetConstant",
        "TargetConstant",
        "TargetDefinition",
    ] {
        let file = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/corpus/scoped-value-target/specifications")
            .join(name)
            .join(format!("{name}.tla"));
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], "invariant-violation", "{name}");
        }
        let request = symbolic::CheckRequest::new(
            file.clone(),
            file.with_extension("cfg"),
            Strategy::Symbolic,
        );
        let mut rows: Vec<Row> = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone())).expect("check");
        let row = rows.pop().expect("a row");
        // A route may refuse by name, but not call the model correct.
        assert_ne!(
            row.get("verdict"),
            Some(&Json::from("success")),
            "{name}: {row:?}"
        );
    }
}
