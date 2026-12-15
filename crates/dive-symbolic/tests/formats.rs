//! Format versioning (#1416): the source digest, and the previous version
//! of each stored format as the Python preview wrote it.
//!
//! The artifacts under `crates/dive-api/tests/fixtures/symbolic-formats/`
//! come from the Python engine itself and are frozen; its generator was removed with the Python engine. A node list must read back to the same diagram; a
//! receipt, cache or seal the Python engine signed must be authentic under
//! the key and still authorize nothing here, so every obligation it lists is
//! discharged again.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::path::{Path, PathBuf};

use dive_bdd::{BddManager as _, Config, NativeManager, PredicateNode, PredicateNodes, Var};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::seal::{self, CacheFile, CacheStatus, Closure, ObligationCache, Receipt};
use dive_symbolic::{Json, Limits, formats};
use num_bigint::BigInt;
use serde_json::Value;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixtures() -> PathBuf {
    root().join("crates/dive-api/tests/fixtures/symbolic-formats")
}

fn read(name: &str) -> String {
    std::fs::read_to_string(fixtures().join(name)).expect("a fixture")
}

fn value(text: &str) -> Value {
    serde_json::from_str(text).expect("JSON")
}

fn manifest() -> Value {
    value(&read("python-preview.json"))
}

fn artifact(name: &str) -> (Value, Value) {
    let manifest = manifest();
    let entry = manifest["artifacts"][name].clone();
    let file = entry["file"].as_str().expect("a file name").to_owned();
    (entry, value(&read(&format!("python-preview/{file}"))))
}

fn key() -> Vec<u8> {
    let hex = manifest()["key"].as_str().expect("a key").to_owned();
    (0..hex.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).expect("hex"))
        .collect()
}

/// The fixture value as the engine's JSON. Python packs with sorted keys, so
/// the order `serde_json` gives objects does not matter.
fn json(value: &Value) -> Json {
    match value {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(*flag),
        Value::Number(number) => number.as_i64().map_or_else(
            || Json::Float(number.as_f64().expect("a float")),
            |int| Json::Int(BigInt::from(int)),
        ),
        Value::String(text) => Json::from(text.as_str()),
        Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        Value::Object(members) => {
            Json::object(members.iter().map(|(key, item)| (key.clone(), json(item))))
        }
    }
}

fn reference(value: &Value) -> i64 {
    value.as_i64().expect("a node reference")
}

/// The node list of a stored predicate document.
fn nodes(document: &Value) -> PredicateNodes {
    PredicateNodes {
        nodes: document["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .map(|node| PredicateNode {
                bit: u32::try_from(reference(&node[0])).expect("a bit"),
                low: reference(&node[1]),
                high: reference(&node[2]),
            })
            .collect(),
        roots: vec![reference(&document["root"])],
    }
}

/// Reads a stored node list over `bits` decision variables and writes it
/// again; returns the written list and the number of states it holds.
fn round_trip(document: &Value, bits: u32) -> (PredicateNodes, num_bigint::BigUint) {
    let mut manager =
        NativeManager::from_order((0..bits).map(|bit| format!("b{bit}")), Config::default())
            .expect("a manager");
    let vars: Vec<Var> = (0..bits).map(Var::new).collect();
    let [states] = <[_; 1]>::try_from(
        manager
            .import_nodes(&vars, &nodes(document))
            .expect("a readable node list"),
    )
    .expect("one root");
    let count = manager.sat_count(&states, &vars).expect("a count");
    (
        manager.export_nodes(&vars, &[&states]).expect("an export"),
        count,
    )
}

/// The build script that computes [`dive_symbolic::SOURCE_DIGEST`].
#[path = "../build.rs"]
#[allow(dead_code, reason = "its `main` runs as the build script")]
mod build_script;

/// The covered crates and the sources each one's build script digests.
const COVERED: &[(&str, &str)] = &[
    ("dive-bdd", r#"["src"]"#),
    ("dive-symbolic", r#"["src"]"#),
    ("dive-eval", r#"["src"]"#),
    ("dive-model", r#"["src"]"#),
    ("dive-ir", r#"["src"]"#),
    ("dive-value", r#"["src"]"#),
    ("dive-trace", r#"["src"]"#),
    ("dive-api", r#"["src/symbolic.rs", "src/symbolic"]"#),
];

#[test]
fn the_source_digest_follows_paths_and_bytes_in_any_order() {
    let entry = |path: &str, bytes: &[u8]| (path.to_owned(), bytes.to_vec());
    let base = build_script::digest(&mut [entry("src/a.rs", b"a"), entry("src/b.rs", b"b")]);
    assert_eq!(base.len(), 64);
    assert_eq!(
        base,
        build_script::digest(&mut [entry("src/b.rs", b"b"), entry("src/a.rs", b"a")]),
        "file order does not matter"
    );
    for changed in [
        [entry("src/a.rs", b"a "), entry("src/b.rs", b"b")],
        [entry("src/c.rs", b"a"), entry("src/b.rs", b"b")],
        [entry("src/a.rs", b"ab"), entry("src/b.rs", b"")],
        [entry("src/a.rsb", b""), entry("src/b.rs", b"b")],
    ] {
        assert_ne!(
            base,
            build_script::digest(&mut changed.clone()),
            "{changed:?}"
        );
    }
    // Paths are written with `/` whatever the platform's separator.
    let nested = Path::new("src").join("whole").join("seal.rs");
    assert_eq!(build_script::relative(&nested), "src/whole/seal.rs");
}

#[test]
fn the_source_digest_is_of_this_package() {
    let package = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    for root in build_script::ROOTS {
        build_script::collect(package, Path::new(root), &mut files).expect("a covered root");
    }
    let mut entries: Vec<_> = files
        .iter()
        .map(|file| {
            let bytes = std::fs::read(package.join(file)).expect("a covered file");
            (build_script::relative(file), bytes)
        })
        .collect();
    assert!(entries.iter().any(|(path, _)| path == "src/formats.rs"));
    assert_eq!(
        build_script::digest(&mut entries),
        dive_symbolic::SOURCE_DIGEST
    );
}

#[test]
fn every_covered_crate_ships_the_same_build_script() {
    let ours = std::fs::read_to_string(root().join("crates/dive-symbolic/build.rs"))
        .expect("the build script");
    let shape = |text: &str| -> String {
        text.lines()
            .filter(|line| !line.starts_with("pub(crate) const ROOTS"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    for (name, roots) in COVERED {
        let crate_dir = root().join("crates").join(name);
        let script = std::fs::read_to_string(crate_dir.join("build.rs")).expect("a build script");
        assert_eq!(shape(&script), shape(&ours), "{name}/build.rs");
        assert!(
            script.contains(&format!("pub(crate) const ROOTS: &[&str] = &{roots};")),
            "{name} covers {roots}"
        );
        let manifest = std::fs::read_to_string(crate_dir.join("Cargo.toml")).expect("a manifest");
        assert!(
            manifest.contains(r#""/build.rs""#),
            "{name} ships its build script"
        );
    }
}

#[test]
fn preview_files_carry_the_current_format_names() {
    let manifest = manifest();
    let artifacts = &manifest["artifacts"];
    for (name, file, row) in [
        ("predicate", formats::PREDICATE, Some(formats::REPORT)),
        ("closure", formats::PREDICATE, Some(formats::PROPERTY_PROOF)),
        ("whole", formats::WHOLE_PREDICATE, Some(formats::REPORT)),
        (
            "certificate",
            formats::FINITE_INDUCTION_CERTIFICATE,
            Some(formats::FINITE_INDUCTION_REPORT),
        ),
        ("named", formats::NAMED_INDUCTION, None),
        (
            "support",
            formats::OCCUPANCY_SUPPORT,
            Some(formats::OCCUPANCY_REPORT),
        ),
    ] {
        let (entry, document) = artifact(name);
        assert_eq!(document["format"], file, "{name}");
        if let Some(row) = row {
            assert_eq!(entry["row"]["format"], row, "{name} row");
        }
        assert!(artifacts[name].is_object());
    }
    // The path receipt keeps its query under "binding".
    let (_, path) = artifact("path");
    assert_eq!(path["binding"]["format"], formats::PATH_RECEIPT_V1);
}

#[test]
fn a_preview_node_list_reads_back_to_the_same_diagram() {
    // Counter: x in 0..3 on bits 0 and 1, y in 0..1 on bit 2. The predicate
    // is the reachable set, so it holds as many states as Python counted.
    let (entry, document) = artifact("predicate");
    let (written, count) = round_trip(&document, 3);
    assert_eq!(written, nodes(&document));
    assert_eq!(
        written.to_json().expect("one root"),
        read("python-preview/predicate.json").trim_end()
    );
    assert_eq!(
        count,
        entry["row"]["distinct"].as_u64().expect("a count").into()
    );

    // A property proof's predicate is the same node list with a receipt
    // beside it, over the support bits the row names.
    let (entry, document) = artifact("closure");
    let bits = u32::try_from(entry["row"]["support_bits"].as_u64().expect("bits")).expect("few");
    assert_eq!(round_trip(&document, bits).0, nodes(&document));

    // The whole-values predicate is a node list too, with a layout digest
    // and a seal beside it.
    let (entry, document) = artifact("whole");
    let (written, count) = round_trip(&document, 4);
    assert_eq!(written, nodes(&document));
    assert_eq!(
        count,
        entry["row"]["distinct"].as_u64().expect("a count").into()
    );
}

#[test]
fn a_preview_closure_receipt_is_authentic_and_authorizes_nothing() {
    let (_, document) = artifact("closure");
    let receipt = &document["closure_receipt"];
    let key = key();
    let signed = Json::Array(vec![json(&receipt["context"]), json(&receipt["actions"])]);
    let mac = receipt["mac"].as_str().expect("a MAC");
    assert!(seal::verify(&key, &signed, mac).expect("a MAC check"));
    assert!(!seal::verify(&[0; 32], &signed, mac).expect("a MAC check"));

    // Any receipt this engine derives binds formats::IMPLEMENTATION, which
    // no Python context contains, so the stored rows match none of its
    // actions and every obligation is discharged again.
    let mut manager = Manager::new(&Limits::default()).expect("a manager");
    let x = manager.current(Bit(0)).expect("a bit");
    let truth = manager.constant(true);
    let nothing = manager.constant(false);
    let empty = Json::Array(vec![]);
    let effects = [(truth.clone(), vec![("b0".to_owned(), x.clone())])];
    let closure = Closure {
        names: &empty,
        layout: &empty,
        bindings: &empty,
        property: "Diagonal",
        candidate: &x,
        constraint: &truth,
        initial: &x,
        invalid_sources: &nothing,
        properties: &[],
        effects: &effects,
    };
    let ours = Receipt::new(&key, &mut manager, &closure).expect("a receipt");
    assert_ne!(ours.context(), receipt["context"]);
    assert!(ours.checked(&json(receipt)).expect("a check").is_empty());
}

#[test]
fn a_preview_obligation_cache_is_authentic_and_incompatible() {
    let (entry, document) = artifact("cache");
    let key = key();
    let raw = read("python-preview/cache.json");
    assert_eq!(document["context"], entry["context"]);
    let signed = Json::Array(vec![
        json(&document["context"]),
        json(&document["obligations"]),
        json(&document["groups"]),
    ]);
    let mac = document["mac"].as_str().expect("a MAC");
    assert!(seal::verify(&key, &signed, mac).expect("a MAC check"));

    // Opened under the very namespace Python used, the file is another
    // implementation's: nothing is retained and every obligation is
    // discharged again.
    let namespace = json(&entry["namespace"]);
    let mut cache =
        ObligationCache::open(&key, &namespace, CacheFile::Bytes(raw.as_bytes())).expect("a cache");
    assert_eq!(cache.status(), CacheStatus::Incompatible);
    let premise = Json::Array(vec![Json::from("premise")]);
    let mut discharged = false;
    assert!(
        cache
            .unsat(&premise, false, || {
                discharged = true;
                Ok(true)
            })
            .expect("an answer")
    );
    assert!(discharged);
    let finished = cache.finish().expect("a finish");
    assert_eq!(finished.reuse.retained, 0);

    // The file this engine writes in its place authenticates next time.
    let file = finished.file.expect("a file");
    let again = ObligationCache::open(&key, &namespace, CacheFile::Bytes(&file)).expect("a cache");
    assert_eq!(again.status(), CacheStatus::Authenticated);
}

#[test]
fn a_preview_certificate_seal_binds_the_python_implementation() {
    let (entry, document) = artifact("certificate");
    let key = key();
    let manifest = manifest();
    let mut body = document.clone();
    let seal = body
        .as_object_mut()
        .expect("an object")
        .remove("seal")
        .expect("a seal");
    let seal = seal.as_str().expect("a seal");
    let sealed = |implementation: Json| {
        Json::Array(vec![
            Json::from(formats::FINITE_INDUCTION_CERTIFICATE),
            implementation,
            json(&entry["worker"]),
            json(&body),
        ])
    };
    let python = sealed(json(&manifest["implementation"]));
    assert!(seal::verify(&key, &python, seal).expect("a MAC check"));
    let ours = sealed(Json::from(formats::IMPLEMENTATION.as_str()));
    assert!(!seal::verify(&key, &ours, seal).expect("a MAC check"));
}
