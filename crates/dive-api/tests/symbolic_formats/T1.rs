//! Slice T1: the path receipt.
//!
//! dive writes `dive-symbolic-path-receipt-v2`, bound to the canonical
//! digest of the exported document, and reads the
//! `dive-symbolic-path-receipt-v1` files of the Python preview, which bound
//! the exporter's bytes and binary instead. Both are verified by a full
//! check whose result must equal the stored one.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, InputFormat, Outcome, PathReceipt, Status, Strategy};
use dive_symbolic::{Json, Row, path, pyjson};

/// The digests of the preview's `PathControls.tla` and `PathControls.cfg`.
const SOURCES: [&str; 2] = [
    "88604ee8c33356830d8d304fe989a04f50a478d6196df5f735ab20cc25ff9085",
    "c51a1ac011d35d1248b8ebaaf6b5705e0aadeaf5a15251eee658cea47a9a5f30",
];

/// The receipt of bounds 0 and 2 with a 2-induction step on
/// `PathControls`, byte for byte, but for the document digest.
const RECEIPT_V2: &str = concat!(
    r#"{"binding": {"bounds": [0, 2], "format": "dive-symbolic-path-receipt-v2", "#,
    r#""input_sha256": "INPUT", "k_induction": 2, "source_sha256": ["#,
    r#""88604ee8c33356830d8d304fe989a04f50a478d6196df5f735ab20cc25ff9085", "#,
    r#""c51a1ac011d35d1248b8ebaaf6b5705e0aadeaf5a15251eee658cea47a9a5f30"], "#,
    r#""type_invariant": "TypeOK"}, "result": {"completed_bounds": ["#,
    r#"{"admitted_states": 1, "bad_prefix": "unsat", "executions": "sat", "path_bound": 0}, "#,
    r#"{"admitted_states": 1, "bad_prefix": "unsat", "executions": "sat", "path_bound": 2}], "#,
    r#""induction": {"base": "unsat", "bound": 2, "final_assignment": {"x": 3}, "step": "sat"}, "#,
    r#""model_proved": false, "verdict": "induction-inconclusive"}}"#,
    "\n"
);

fn models() -> PathBuf {
    super::fixtures().join("python-preview/models")
}

fn preview() -> PathBuf {
    super::fixtures().join("python-preview/path.json")
}

/// A directory of its own for one test, removed afterwards.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("dive-path-receipt-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Self(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The status of a k-induction whose step does not close, as this model's
/// does not.
const UNPROVED: Status = Status::Unsupported;

/// Bounds 0 and 2 with a 2-induction step on the preview's model.
fn run(bounds: Vec<u32>, receipt: PathReceipt) -> (Status, Row) {
    run_in(bounds, receipt, false)
}

/// [`run`] in the TLC profile when `compat_tlc`.
fn run_in(bounds: Vec<u32>, receipt: PathReceipt, compat_tlc: bool) -> (Status, Row) {
    let mut request = CheckRequest::new(
        models().join("PathControls.tla"),
        models().join("PathControls.cfg"),
        Strategy::symbolic_path(bounds, Some(2), receipt),
    );
    request.type_invariant = Some("TypeOK".to_owned());
    request.compat_tlc = compat_tlc;
    let mut printed = Vec::new();
    let outcome =
        symbolic::check(&request, &mut |row| printed.push(row.clone())).expect("a valid request");
    let Outcome::Done(status) = outcome else {
        panic!("no row: {outcome:?}");
    };
    assert_eq!(printed.len(), 1, "{printed:?}");
    (status, printed.remove(0))
}

fn verify(path: &Path) -> (Status, Row) {
    run(vec![0, 2], PathReceipt::new(None, Some(path.to_owned())))
}

fn plain(json: &Json) -> serde_json::Value {
    serde_json::from_str(&pyjson::dumps(json).expect("JSON text")).expect("JSON")
}

fn reason(row: &Row) -> &str {
    row.get("reason").and_then(Json::as_str).unwrap_or_default()
}

#[test]
fn a_preview_path_receipt_verifies_by_a_full_check() {
    let (status, row) = verify(&preview());
    assert_eq!(status, UNPROVED, "{row:?}");
    assert_eq!(row.get("receipt_rechecked"), Some(&Json::Bool(true)));
    let manifest = super::manifest();
    let written = manifest["artifacts"]["path"]["row"]
        .as_object()
        .expect("the row Python printed");
    for (key, value) in written {
        if key == "query" {
            // The query is the binding of this run: version 2.
            continue;
        }
        let ours = row.get(key).map(plain);
        assert_eq!(ours.as_ref(), Some(value), "{key}");
    }
    let query = row.get("query").expect("a query");
    assert_eq!(
        query.get("format").and_then(Json::as_str),
        Some(dive_symbolic::formats::PATH_RECEIPT)
    );
    assert_eq!(
        query.get("source_sha256").map(plain),
        Some(serde_json::json!(SOURCES))
    );
}

/// An edit of a receipt document.
type Edit = fn(&mut serde_json::Value);

#[test]
fn an_edited_preview_receipt_is_refused() {
    let scratch = Scratch::new("edited");
    let original: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(preview()).expect("the preview receipt"))
            .expect("JSON");
    let edits: [(&str, Edit, &str); 4] = [
        (
            "proved",
            |receipt| receipt["result"]["model_proved"] = true.into(),
            "path receipt differs from freshly checked obligations",
        ),
        (
            "source",
            |receipt| receipt["binding"]["source_sha256"][0] = "00".into(),
            "path receipt does not match the bound query",
        ),
        (
            "member",
            |receipt| receipt["binding"]["extra"] = 1.into(),
            "path receipt does not match the bound query",
        ),
        (
            "version",
            |receipt| receipt["binding"]["format"] = "dive-symbolic-path-receipt-v0".into(),
            "path receipt does not match the bound query",
        ),
    ];
    for (name, edit, refusal) in edits {
        let mut receipt = original.clone();
        edit(&mut receipt);
        let file = scratch.0.join(format!("{name}.json"));
        std::fs::write(&file, receipt.to_string()).expect("an edited receipt");
        let (status, row) = verify(&file);
        assert_eq!(status, Status::Unsupported, "{name}");
        assert_eq!(reason(&row), refusal, "{name}");
    }
}

/// A receipt written in one profile is not reused in the other, in either
/// direction; each verifies in its own.
#[test]
fn a_receipt_is_bound_to_its_profile() {
    let scratch = Scratch::new("profiles");
    for (written, read) in [(false, true), (true, false)] {
        let file = scratch.0.join(format!("receipt-{written}.json"));
        let (status, row) = run_in(
            vec![0, 2],
            PathReceipt::new(Some(file.clone()), None),
            written,
        );
        assert_eq!(status, UNPROVED, "{row:?}");
        let (status, row) = run_in(vec![0, 2], PathReceipt::new(None, Some(file.clone())), read);
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(reason(&row), "path receipt does not match the bound query");
        let (status, row) = run_in(vec![0, 2], PathReceipt::new(None, Some(file)), written);
        assert_eq!(status, UNPROVED, "{row:?}");
    }
}

#[test]
fn the_receipt_is_v2_bound_to_the_canonical_input() {
    let scratch = Scratch::new("v2");
    let file = scratch.0.join("receipt.json");
    let (status, row) = run(vec![2, 0, 2], PathReceipt::new(Some(file.clone()), None));
    assert_eq!(status, UNPROVED, "{row:?}");
    let input = symbolic::export_file(
        &models().join("PathControls.tla"),
        &models().join("PathControls.cfg"),
        InputFormat::Safety,
        symbolic::Profile::Default,
    )
    .expect("the exported model");
    let digest = path::input_digest(&input).expect("a digest");
    let written = std::fs::read_to_string(&file).expect("the receipt");
    assert_eq!(written, RECEIPT_V2.replace("INPUT", &digest));
    let query = row.get("query").expect("a query");
    assert_eq!(
        plain(query),
        serde_json::from_str::<serde_json::Value>(&written).expect("JSON")["binding"]
    );

    let (status, row) = verify(&file);
    assert_eq!(status, UNPROVED, "{row:?}");
    assert_eq!(row.get("receipt_rechecked"), Some(&Json::Bool(true)));

    let other = scratch.0.join("other.json");
    std::fs::write(&other, written.replace(&digest, &"0".repeat(64))).expect("a receipt");
    let (_, row) = verify(&other);
    assert_eq!(reason(&row), "path receipt does not match the bound query");
}
