//! Format versioning (#1416): the identity epoch, and the previous version
//! of each stored format as the Python preview wrote it.
//!
//! The artifacts under `crates/dive-api/tests/fixtures/symbolic-formats/`
//! come from the Python engine itself (`make_python_preview.py` there
//! documents each one). A node list must read back to the same diagram; a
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

/// Every file under [`formats::EPOCH_COVERS`], as absolute paths.
fn covered_files(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for covered in formats::EPOCH_COVERS {
        let path = root.join(covered);
        if covered.ends_with('/') {
            let mut pending = vec![path];
            while let Some(directory) = pending.pop() {
                for entry in std::fs::read_dir(&directory).expect("a covered directory") {
                    let entry = entry.expect("an entry").path();
                    if entry.is_dir() {
                        pending.push(entry);
                    } else {
                        files.push(entry);
                    }
                }
            }
        } else {
            assert!(path.is_file(), "{covered} is covered but missing");
            files.push(path);
        }
    }
    files
}

/// Whether `relative`, a path from the workspace root, is under
/// [`formats::EPOCH_COVERS`].
fn is_covered(relative: &str) -> bool {
    formats::EPOCH_COVERS.iter().any(|covered| {
        if covered.ends_with('/') {
            relative.starts_with(covered)
        } else {
            relative == *covered
        }
    })
}

/// The first-level `dive_trace` names `text` refers to through a path: `m`
/// for `dive_trace::m::...`, and each leading name of a brace list such as
/// `dive_trace::{m, n::f}`.
///
/// # Errors
///
/// A glob import (`dive_trace::*`, also inside a brace list) and a renamed
/// crate (`dive_trace as t`), whose uses this scan cannot see.
fn trace_names(text: &str) -> Result<Vec<String>, String> {
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let crate_name = "dive_trace";
    let mut names = Vec::new();
    let mut from = 0;
    while let Some(found) = text[from..].find(crate_name) {
        let at = from + found;
        from = at + crate_name.len();
        if text[..at].chars().next_back().is_some_and(ident)
            || text[from..].chars().next().is_some_and(ident)
        {
            continue;
        }
        let rest = text[from..].trim_start();
        if let Some(renamed) = rest.strip_prefix("as")
            && renamed.starts_with(char::is_whitespace)
        {
            return Err(format!("{crate_name} is renamed with `as`"));
        }
        let Some(path) = rest.strip_prefix("::") else {
            continue;
        };
        let path = path.trim_start();
        let items: Vec<&str> = if let Some(list) = path.strip_prefix('{') {
            let mut depth = 0_usize;
            let mut items = Vec::new();
            let mut item_start = 0;
            let mut close = None;
            for (i, c) in list.char_indices() {
                match c {
                    '{' => depth += 1,
                    '}' if depth == 0 => {
                        close = Some(i);
                        break;
                    }
                    '}' => depth -= 1,
                    ',' if depth == 0 => {
                        items.push(&list[item_start..i]);
                        item_start = i + 1;
                    }
                    _ => {}
                }
            }
            let close = close.ok_or_else(|| format!("an unclosed {crate_name} brace list"))?;
            items.push(&list[item_start..close]);
            items
        } else {
            vec![path]
        };
        for item in items {
            let item = item.trim_start();
            if item.starts_with('*') {
                return Err(format!("a glob import of {crate_name}"));
            }
            let name: String = item.chars().take_while(|&c| ident(c)).collect();
            if !name.is_empty() && name != "self" && !names.contains(&name) {
                names.push(name);
            }
        }
    }
    Ok(names)
}

#[test]
fn trace_names_reads_paths_and_brace_lists() {
    let read = |text: &str| trace_names(text).expect("readable");
    assert_eq!(read("dive_trace::value_json::to_json(&v)"), ["value_json"]);
    assert_eq!(
        read("use dive_trace::{value_json::{from_json, to_json}, other, self};"),
        ["value_json", "other"]
    );
    assert_eq!(read("use dive_trace :: { a ,\n b::c };"), ["a", "b"]);
    assert_eq!(
        read("my_dive_trace::x; dive_tracer::y"),
        Vec::<String>::new()
    );
    assert!(trace_names("use dive_trace::*;").is_err());
    assert!(trace_names("use dive_trace::{value_json, *};").is_err());
    assert!(trace_names("extern crate dive_trace as trace;").is_err());
    assert!(trace_names("use dive_trace::{a, b").is_err());
}

/// A `dive-trace` item that covered code uses can change what a sealed
/// artifact reads back, such as the value decoder of a finite-induction
/// table, so the module it comes from must be covered too. A name that is
/// not a covered module file or directory, a crate-root item included, fails.
#[test]
fn the_epoch_covers_the_trace_modules_covered_code_uses() {
    let root = root();
    let mut uncovered = Vec::new();
    for file in covered_files(&root) {
        let text = std::fs::read_to_string(&file).expect("a UTF-8 source");
        let names =
            trace_names(&text).unwrap_or_else(|error| panic!("{}: {error}", file.display()));
        for name in names {
            let file_path = format!("crates/dive-trace/src/{name}.rs");
            let dir_path = format!("crates/dive-trace/src/{name}/");
            if !is_covered(&file_path) && !is_covered(&dir_path) && !uncovered.contains(&name) {
                uncovered.push(name);
            }
        }
    }
    assert!(
        uncovered.is_empty(),
        "covered sources use dive_trace names the epoch does not cover: {uncovered:?}"
    );
}

#[test]
fn the_epoch_covers_the_discharge_sources() {
    let root = root();
    let files = covered_files(&root);
    let mut pairs: Vec<(String, String)> = files
        .into_iter()
        .map(|file| {
            let name = file
                .strip_prefix(&root)
                .expect("inside the workspace")
                .components()
                .map(|part| part.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            let text = std::fs::read_to_string(&file).expect("a UTF-8 source");
            (name, text)
        })
        .collect();
    pairs.retain(|(name, _)| name != formats::EPOCH_EXCLUDES);
    pairs.sort();
    let digest = seal::digest(&Json::Array(
        pairs
            .into_iter()
            .map(|(name, text)| Json::Array(vec![Json::from(name), Json::from(text)]))
            .collect(),
    ))
    .expect("a digest");
    assert_eq!(
        digest,
        formats::EPOCH_SOURCES,
        "a source the identity epoch covers changed: bump formats::EPOCH to {} and set \
         formats::EPOCH_SOURCES to \"{digest}\"",
        formats::EPOCH + 1
    );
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
    let ours = sealed(Json::from(formats::IMPLEMENTATION));
    assert!(!seal::verify(&key, &ours, seal).expect("a MAC check"));
}
