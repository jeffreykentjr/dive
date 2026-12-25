//! A cfg entry on a standard operator reaches the root's uses of it and leaves
//! other `INSTANCE` copies alone, on every route, as in TLC (#2230).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::symbolic::{self, Json, PathReceipt, Row, Strategy};
use dive_api::{CheckRequest, check_file};

fn file(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/standard-operator-copies/specifications")
        .join(name)
        .join(format!("{name}.tla"))
}

/// Each invariant fails only on the values TLC computes, `<<1, 7>>`.
#[test]
fn other_copies_keep_the_standard_operator() {
    for name in ["NamedCopy", "LocalCopy", "NamedCopyWith"] {
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file(name).with_extension("cfg")),
                file: file(name),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], "invariant-violation", "{name}");
        }
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![1], None, PathReceipt::default()),
        ] {
            let request = symbolic::CheckRequest::new(
                file(name),
                file(name).with_extension("cfg"),
                strategy,
            );
            let mut rows: Vec<Row> = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone())).expect("check");
            let row = rows.pop().expect("a row");
            assert_eq!(
                row.get("verdict"),
                Some(&Json::from("invariant-violation")),
                "{name}: {row:?}"
            );
        }
    }
}
