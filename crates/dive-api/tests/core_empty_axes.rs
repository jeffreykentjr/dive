//! A product, record set or function set with an empty axis beside one that
//! TLC cannot list, or that is not a set (#2665). TLC reads the axes from the
//! left and stops at the empty one. Core's search and the independent replay
//! must both give TLC's answer.

#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;

const MODEL: &str = "empty-axis-enumeration/specifications/EmptyAxis";

fn conformance(folder: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance")
        .join(folder)
        .join(MODEL)
}

/// Every configuration of the corpus.
fn names() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(conformance("corpus"))
        .expect("corpus")
        .filter_map(|entry| {
            let path = entry.expect("entry").path();
            let stem = path.file_stem()?.to_str()?.to_owned();
            (path.extension()? == "cfg").then_some(stem)
        })
        .collect();
    names.sort();
    names
}

#[test]
fn an_axis_after_an_empty_one_is_not_read() {
    let names = names();
    assert_eq!(names.len(), 19);
    let mut refused = Vec::new();
    for name in &names {
        let path = conformance("golden/tlc-2026.10.06.014338").join(format!("{name}.cfg.json"));
        let golden: serde_json::Value =
            serde_json::from_slice(&std::fs::read(path).expect("golden")).expect("golden JSON");
        let expected = &golden["result"];
        for compat_tlc in [false, true] {
            let folder = conformance("corpus");
            let report = dive_api::check_file(&dive_api::CheckRequest {
                file: folder.join("EmptyAxis.tla"),
                config: Some(folder.join(format!("{name}.cfg"))),
                workers: Some(1),
                compat_tlc,
                ..dive_api::CheckRequest::default()
            })
            .expect("check runs");
            let row = report.to_json();
            if row["verdict"] == "unsupported" {
                refused.push(format!("{name}/{compat_tlc}"));
                continue;
            }
            assert_eq!(
                serde_json::json!(report.exit_code_for(ExitConvention::Tlc)),
                expected["exit_code"],
                "{name}/{compat_tlc}: {row:#}"
            );
        }
    }
    // TLC stops at `Compared` and `Size` in the second state, where the
    // infinite axis is beside a nonempty one. Core refuses that by name.
    assert_eq!(refused, REFUSED);
}

/// The configurations Core refuses, with `true` for `--compat=tlc`.
const REFUSED: [&str; 5] = [
    "Compared/false",
    "Compared/true",
    "LazyClaim/true",
    "Size/false",
    "Size/true",
];

/// TLC finds this violation without comparing `x` with `TRUE` in an axis
/// beside the empty one, and so does the replay.
#[test]
fn a_replay_does_not_compare_the_elements_beside_an_empty_axis() {
    let folder = conformance("corpus");
    for compat_tlc in [false, true] {
        let model = dive_api::trace::SpecModel::load(
            &folder.join("EmptyAxis.tla"),
            &folder.join("LazyClaim.cfg"),
            &dive_api::trace::TraceOptions {
                compat_tlc,
                run: Some((0, 0)),
                ..Default::default()
            },
        )
        .expect("trace model");
        let trace = dive_api::trace::TraceDoc::from_json(&serde_json::json!({
            "format": "dive-trace", "version": 1, "variables": ["x"],
            "states": [{"values": {"x": 0}}, {"values": {"x": 1}}],
            "ending": {"kind": "invariant", "name": "LazyClaim"},
        }))
        .expect("trace document");
        assert_eq!(
            model.validate(&trace).validation,
            dive_api::trace::Validation::Valid,
            "{compat_tlc}"
        );
    }
}

/// The empty field decides whichever field the alphabet or the module puts
/// first (#2685). TLC reads the fields in the order of the module: it finds
/// this violation when the empty one comes first, and stops when it does not.
#[test]
fn an_empty_field_decides_a_record_set_in_any_order() {
    let source = std::fs::read_to_string(
        conformance("corpus")
            .with_file_name("FieldOrder")
            .join("FieldOrder.tla"),
    )
    .expect("module");
    let folder = std::env::temp_dir().join(format!("dive-field-order-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).expect("temporary directory");
    let (module, config) = (folder.join("FieldOrder.tla"), folder.join("FieldOrder.cfg"));
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT EmptyFirst\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("config");
    let set = "[z : Low, y : 7]";
    assert!(source.contains(set));
    for (fields, tlc) in [
        (set, 12),
        ("[y : Low, z : 7]", 12),
        ("[z : 7, y : Low]", 75),
        ("[y : 7, z : Low]", 75),
        // A field without a value is an error in either place.
        ("[y : {k \\in {x} : 1 \\div k = 1}, z : Low]", 75),
        ("[z : {k \\in {x} : 1 \\div k = 1}, y : Low]", 75),
        ("[z : Low, y : {k \\in {x} : 1 \\div k = 1}]", 75),
    ] {
        std::fs::write(&module, source.replace(set, fields)).expect("module");
        let tla = if fields.contains("div") { 75 } else { 12 };
        for (compat_tlc, exit) in [(false, tla), (true, tlc)] {
            let report = dive_api::check_file(&dive_api::CheckRequest {
                file: module.clone(),
                config: Some(config.clone()),
                workers: Some(1),
                compat_tlc,
                ..dive_api::CheckRequest::default()
            })
            .expect("check runs");
            let found = report.exit_code_for(ExitConvention::Tlc);
            assert_eq!(found, exit, "{fields}/{compat_tlc}: {:#}", report.to_json());
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
}

/// The axes are evaluated before the set is enumerated, so an axis without a
/// value is TLC's error (exit 75) also after an empty one.
#[test]
fn an_axis_without_a_value_is_an_error_after_an_empty_one() {
    let folder = std::env::temp_dir().join(format!("dive-empty-axes-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).expect("temporary directory");
    let (module, config) = (folder.join("M.tla"), folder.join("M.cfg"));
    std::fs::write(
        &module,
        r"---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Inv == \E q \in ({k \in 0..2 : k < x} \X {k \in {x} : 1 \div k = 1}) : TRUE
====
",
    )
    .expect("module");
    std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("config");
    for compat_tlc in [false, true] {
        let report = dive_api::check_file(&dive_api::CheckRequest {
            file: module.clone(),
            config: Some(config.clone()),
            workers: Some(1),
            compat_tlc,
            ..dive_api::CheckRequest::default()
        })
        .expect("check runs");
        assert_eq!(
            report.exit_code_for(ExitConvention::Tlc),
            75,
            "{:#}",
            report.to_json()
        );
    }
    let _ = std::fs::remove_dir_all(&folder);
}
