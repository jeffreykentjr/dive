//! Symbolic formats (#1416) read through the public API: the previous
//! version of each stored format, as the Python preview wrote it, and the
//! capabilities a caller probes for.
//!
//! `fixtures/symbolic-formats/make_python_preview.py` documents the
//! artifacts. The node lists, receipts, caches and seals are read in
//! `crates/dive-symbolic/tests/formats.rs`; this file covers the ones that
//! need the exporter. A driver slice adds the read test of its own format
//! here when it lands.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, InputFormat};
use dive_symbolic::occupancy::{predicate, source};

#[path = "symbolic_formats/A1.rs"]
mod a1;

#[path = "symbolic_formats/I1.rs"]
mod i1;
#[path = "symbolic_formats/T1.rs"]
mod t1;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/symbolic-formats")
}

fn manifest() -> serde_json::Value {
    let text = std::fs::read_to_string(fixtures().join("python-preview.json")).expect("manifest");
    serde_json::from_str(&text).expect("JSON")
}

#[test]
fn a_preview_occupancy_support_reads_and_verifies_as_python_did() {
    let models = fixtures().join("python-preview/models");
    let input = symbolic::export_file(
        &models.join("Arm.tla"),
        &models.join("Arm.cfg"),
        InputFormat::Safety,
        symbolic::Profile::Default,
    )
    .expect("an exported model");
    let model = source::admit(&input, "Bounds").expect("an occupancy model");
    let bytes = std::fs::read(fixtures().join("python-preview/support.json")).expect("support");
    let masks = predicate::load(&model, &bytes).expect("a readable support predicate");
    assert_eq!(
        predicate::store(&model, &masks).expect("a support file"),
        bytes
    );
    let verified = &manifest()["artifacts"]["support"]["verified"];
    assert_eq!(
        predicate::verify(&model, &masks)
            .expect("a verdict")
            .as_deref(),
        verified["failed_obligation"].as_str()
    );
}

#[test]
fn capabilities_list_what_the_python_installation_listed() {
    // package-worker.py marks each capability in its CAPABILITIES tuple with an
    // empty file under capabilities/; capabilities() replaces that directory.
    let script = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/symbolic/package-worker.py"),
    )
    .expect("the packaging script");
    let (_, block) = script
        .split_once("CAPABILITIES = (\n")
        .expect("the CAPABILITIES tuple");
    let (block, _) = block.split_once("\n)").expect("the end of CAPABILITIES");
    let marked: Vec<&str> = block
        .lines()
        .map(|line| line.trim().trim_end_matches(',').trim_matches('"'))
        .filter(|name| !name.is_empty())
        .collect();
    assert!(
        !marked.is_empty(),
        "CAPABILITIES lists at least one capability"
    );
    assert_eq!(symbolic::capabilities(), marked.as_slice());
}

/// A scratch copy of the preview's `Families` model and its closure file.
fn families(name: &str) -> PathBuf {
    let folder = std::env::temp_dir().join(format!(
        "dive-symbolic-formats-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).expect("a scratch folder");
    let models = fixtures().join("python-preview/models");
    for file in ["Families.tla", "Families.cfg"] {
        std::fs::copy(models.join(file), folder.join(file)).expect("a model");
    }
    std::fs::copy(
        fixtures().join("python-preview/closure.json"),
        folder.join("closure.json"),
    )
    .expect("the closure file");
    folder
}

fn property_proof(folder: &Path) -> symbolic::CheckRequest {
    let mut request = symbolic::CheckRequest::new(
        folder.join("Families.tla"),
        folder.join("Families.cfg"),
        symbolic::Strategy::Symbolic,
    );
    request.mode = symbolic::Mode::PropertyProof {
        property: "Diagonal".to_owned(),
    };
    request.type_invariant = Some("TypeOK".to_owned());
    request.proof_key = symbolic::ProofKey::None;
    request
}

fn rows(request: &symbolic::CheckRequest) -> (symbolic::Outcome, Vec<serde_json::Value>) {
    let mut printed = Vec::new();
    let outcome = symbolic::check(request, &mut |row| {
        printed.push(serde_json::from_str(&row.dumps().expect("a row")).expect("JSON"));
    })
    .expect("a valid request");
    (outcome, printed)
}

/// The stable fields of a row, as `make_python_preview.py` keeps them. The
/// preview's rows predate the `profile` member, which this run names as
/// the default profile, and the other checks' members, which name none
/// here and prove deadlock freedom.
fn stable(row: &serde_json::Value) -> serde_json::Value {
    let mut fields = row.as_object().expect("an object").clone();
    assert_eq!(fields.remove("profile"), Some("dive".into()), "{row}");
    for others in ["implied_invariants", "unchecked_invariants"] {
        if let Some(named) = fields.remove(others) {
            assert_eq!(named, serde_json::json!([]), "{row}");
        }
    }
    if let Some(deadlock) = fields.remove("deadlock") {
        assert_eq!(deadlock, serde_json::json!("proved"), "{row}");
    }
    fields.retain(|key, _| key != "module" && key != "config" && !key.ends_with("seconds"));
    serde_json::Value::Object(fields)
}

#[test]
fn a_preview_closure_predicate_verifies_and_is_written_as_python_wrote_it() {
    let folder = families("closure");
    let entry = &manifest()["artifacts"]["closure"];

    // The preview's file, receipt and all, proves the property again; its
    // receipt binds Python's implementation, so nothing is reused.
    let mut verifying = property_proof(&folder);
    verifying.verify_predicate = Some(folder.join("closure.json"));
    let (outcome, printed) = rows(&verifying);
    assert_eq!(outcome, symbolic::Outcome::Done(symbolic::Status::Success));
    let [row] = printed.as_slice() else {
        panic!("one row: {printed:?}")
    };
    assert_eq!(row["format"], entry["row"]["format"]);
    assert_eq!(row["proof"], "inductive-safety");
    assert_eq!(row["closure_sweeps"], 0);
    assert_eq!(row["reused_obligations"], 0);
    assert_eq!(
        row["transition_obligations"],
        entry["row"]["transition_obligations"]
    );

    // A fresh proof prints the preview's row and writes its node list; with
    // no key the file has no receipt.
    let mut writing = property_proof(&folder);
    writing.write_predicate = Some(folder.join("written.json"));
    let (outcome, printed) = rows(&writing);
    assert_eq!(outcome, symbolic::Outcome::Done(symbolic::Status::Success));
    let [row] = printed.as_slice() else {
        panic!("one row: {printed:?}")
    };
    assert_eq!(stable(row), entry["row"]);
    let read = |name: &str| -> serde_json::Value {
        serde_json::from_slice(&std::fs::read(folder.join(name)).expect("a file")).expect("JSON")
    };
    let (written, preview) = (read("written.json"), read("closure.json"));
    assert_eq!(written["nodes"], preview["nodes"]);
    assert_eq!(written["root"], preview["root"]);
    assert!(written.get("closure_receipt").is_none());
    let _ = std::fs::remove_dir_all(&folder);
}

/// An obligation cache written in one profile is not reused in the other,
/// in either direction, and is reused in its own.
#[test]
fn an_obligation_cache_is_bound_to_its_profile() {
    use dive_api::symbolic::{
        NamedInduction, ObligationRequest, Profile, ProofKey, Revision, Status,
    };

    let models = fixtures().join("python-preview/models");
    let work = std::env::temp_dir().join(format!("dive-named-profiles-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).expect("a scratch directory");
    for name in ["Bounds.tla", "Bounds.cfg"] {
        std::fs::copy(models.join(name), work.join(name)).expect("a copied model");
    }
    let input = |profile: Profile, cache: &str| {
        let mut request = ObligationRequest::new(Revision::new(
            work.join("Bounds.tla"),
            work.join("Bounds.cfg"),
        ));
        request.layout = Some("Layout".to_owned());
        request.candidate = Some("All".to_owned());
        request.property = Some("Safety".to_owned());
        request.proof_key = ProofKey::Bytes([7; 32]);
        request.obligation_cache = Some(work.join(cache));
        request.profile = profile;
        let (status, row) = symbolic::named_induction(&NamedInduction::new(request));
        assert_eq!(status, Status::Success, "{row:?}");
        // The reuse report's `input`: new, authenticated or incompatible.
        format!("{:?}", row.get("reuse").expect("a reuse report"))
    };
    for (written, read) in [
        (Profile::Default, Profile::Tlc),
        (Profile::Tlc, Profile::Default),
    ] {
        let cache = format!("cache-{}.json", written.as_str());
        assert!(input(written, &cache).contains("\"new\""));
        assert!(input(read, &cache).contains("\"incompatible\""));
    }
    let cache = "cache-again.json";
    assert!(input(Profile::Default, cache).contains("\"new\""));
    assert!(input(Profile::Default, cache).contains("\"authenticated\""));
    let _ = std::fs::remove_dir_all(&work);
}

#[test]
fn a_preview_named_induction_certificate_is_reproduced() {
    use dive_api::symbolic::{NamedInduction, ObligationRequest, ProofKey, Revision, Status};
    use dive_symbolic::{Json, formats, seal};

    let models = fixtures().join("python-preview/models");
    let work = std::env::temp_dir().join(format!("dive-named-preview-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).expect("a scratch directory");
    for name in ["Bounds.tla", "Bounds.cfg"] {
        std::fs::copy(models.join(name), work.join(name)).expect("a copied model");
    }
    let manifest = manifest();
    let hex = manifest["key"].as_str().expect("a key");
    let mut key = [0_u8; 32];
    for (at, byte) in key.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * at..2 * at + 2], 16).expect("hex");
    }
    let mut request = ObligationRequest::new(Revision::new(
        work.join("Bounds.tla"),
        work.join("Bounds.cfg"),
    ));
    request.layout = Some("Layout".to_owned());
    request.candidate = Some("All".to_owned());
    request.property = Some("Safety".to_owned());
    request.proof_key = ProofKey::Bytes(key);
    request.obligation_cache = Some(work.join("cache.json"));
    let mut run = NamedInduction::new(request);
    run.save = Some(work.join("named.json"));
    let (status, _) = symbolic::named_induction(&run);
    assert_eq!(status, Status::Success);

    // The certificate Python saved, field for field. The input digest binds
    // the exporter's document, which changes whenever the IR does.
    let saved: serde_json::Value =
        serde_json::from_slice(&std::fs::read(work.join("named.json")).expect("a certificate"))
            .expect("JSON");
    let python: serde_json::Value = serde_json::from_slice(
        &std::fs::read(fixtures().join("python-preview/named.json")).expect("the preview"),
    )
    .expect("JSON");
    let without_input = |value: &serde_json::Value| {
        let mut value = value.clone();
        value
            .as_object_mut()
            .expect("an object")
            .remove("input_sha256");
        value
    };
    assert_eq!(without_input(&saved), without_input(&python));
    assert_eq!(saved["format"], formats::NAMED_INDUCTION);

    // The cache namespace is the one VerifiedObligations was opened with,
    // with the profile after the overrides: the file's context is that
    // namespace under this implementation.
    let mut namespace = manifest["artifacts"]["cache"]["namespace"].clone();
    namespace
        .as_array_mut()
        .expect("a namespace")
        .insert(8, serde_json::json!("dive"));
    let namespace = &namespace;
    let cache: serde_json::Value =
        serde_json::from_slice(&std::fs::read(work.join("cache.json")).expect("a cache"))
            .expect("JSON");
    let context = seal::digest(&Json::Array(vec![
        Json::from(formats::OBLIGATION_CACHE),
        to_json(namespace),
        Json::from(formats::IMPLEMENTATION.as_str()),
    ]))
    .expect("a digest");
    assert_eq!(cache["context"].as_str(), Some(context.as_str()));
    let _ = std::fs::remove_dir_all(&work);
}

/// A fixture value as the engine's JSON.
fn to_json(value: &serde_json::Value) -> dive_symbolic::Json {
    use dive_symbolic::Json;
    match value {
        serde_json::Value::Null => Json::Null,
        serde_json::Value::Bool(flag) => Json::Bool(*flag),
        serde_json::Value::Number(number) => Json::from(number.as_i64().expect("an integer")),
        serde_json::Value::String(text) => Json::from(text.as_str()),
        serde_json::Value::Array(items) => Json::Array(items.iter().map(to_json).collect()),
        serde_json::Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, member)| (key.clone(), to_json(member))),
        ),
    }
}

#[test]
fn replay_tiny_finds_the_expected_violation_with_independent_validation() {
    let work = std::env::temp_dir().join(format!("dive-replay-tiny-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).expect("a scratch folder");
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/symbolic/fixtures");
    let module = work.join("ReplayTiny.tla");
    let config = work.join("ReplayTiny.cfg");
    std::fs::copy(fixtures.join("ReplayTiny.tla"), &module).expect("model");
    let source = std::fs::read_to_string(fixtures.join("ReplayTiny.cfg")).expect("configuration");
    std::fs::write(&config, format!("{source}\nINVARIANT NeverDone\n")).expect("bad invariant");
    let (outcome, printed) = rows(&symbolic::CheckRequest::new(
        module,
        config,
        symbolic::Strategy::Symbolic,
    ));
    assert_eq!(
        outcome,
        symbolic::Outcome::Done(symbolic::Status::Violation)
    );
    let [row] = printed.as_slice() else {
        panic!("one row: {printed:?}")
    };
    assert_eq!(row["verdict"], "invariant-violation");
    assert_eq!(
        row["ending"],
        serde_json::json!({"kind": "invariant", "name": "NeverDone"})
    );
    assert_eq!(row["depth"], 3);
    assert_eq!(row["trace_validated"], true);
    let _ = std::fs::remove_dir_all(work);
}
