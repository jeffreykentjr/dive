//! The layout of `--strategy symbolic-path` without `--type-invariant` or a
//! `TypeInvariant` operator (#1820).
//!
//! The first configured invariant that bounds every variable finitely is
//! the layout, and the row's `layout` names it. When a state leaves it, the
//! check starts again over a layout inferred from `Init`, and the verdict
//! is Core's. A receipt of such a check verifies against a fresh check.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    /// A folder holding `Model.tla` and `Model.cfg`.
    fn new(name: &str, module: &str, cfg: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-layout-invariant-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        let folder = Self(path);
        std::fs::write(folder.file("Model.tla"), module)?;
        std::fs::write(folder.file("Model.cfg"), cfg)?;
        Ok(folder)
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// Symbolic paths of up to `bound` steps.
    fn path(
        &self,
        bound: u32,
        receipt: PathReceipt,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, receipt),
        );
        request.trace = Some(self.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }

    /// Core's report at one worker.
    fn core(&self) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
        let request = dive_api::CheckRequest {
            file: self.file("Model.tla"),
            config: Some(self.file("Model.cfg")),
            workers: Some(1),
            ..dive_api::CheckRequest::default()
        };
        Ok(dive_api::check_file(&request)?.to_json())
    }

    /// Replays the word the last path check wrote, independently of it.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Default)?;
        Ok(())
    }
}

/// `value` as the engine's JSON.
fn json(value: &serde_json::Value) -> Json {
    match value {
        serde_json::Value::Null => Json::Null,
        serde_json::Value::Bool(flag) => Json::Bool(*flag),
        serde_json::Value::Number(number) => number
            .as_i64()
            .map_or_else(|| Json::Float(number.as_f64().unwrap_or(0.0)), Json::from),
        serde_json::Value::String(text) => Json::Str(text.clone()),
        serde_json::Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        serde_json::Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, value)| (key.clone(), json(value))),
        ),
    }
}

fn text(row: &Row, key: &str) -> String {
    row.get(key)
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// A counter that stops at 20: more values than eight inferred trials grow
/// a layout by.
const COUNT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 20 /\ x' = x + 1
Safe == x <= 20
TypeOK == x \in 0..20
====
";

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

#[test]
fn a_type_shaped_invariant_is_the_layout() -> Checked {
    let folder = Folder::new("count", COUNT, &format!("{CFG}INVARIANT Safe TypeOK\n"))?;
    let (status, row) = folder.path(12, PathReceipt::default())?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
    assert_eq!(text(&row, "layout"), "invariant:TypeOK", "{row:?}");
    let query = row.get("query").ok_or("no query")?;
    assert_eq!(query.get("type_invariant"), Some(&Json::Null), "{row:?}");
    assert_eq!(
        folder.core()?["verdict"].as_str(),
        Some("success"),
        "Core agrees"
    );
    Ok(())
}

#[test]
fn without_one_the_inferred_layout_grows_to_the_bound() -> Checked {
    let folder = Folder::new("count-safe", COUNT, &format!("{CFG}INVARIANT Safe\n"))?;
    let (status, row) = folder.path(12, PathReceipt::default())?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
    assert_eq!(text(&row, "layout"), "inferred", "{row:?}");
    Ok(())
}

#[test]
fn a_receipt_of_a_chosen_layout_rechecks() -> Checked {
    let folder = Folder::new(
        "count-receipt",
        COUNT,
        &format!("{CFG}INVARIANT Safe TypeOK\n"),
    )?;
    let file = folder.file("receipt.json");
    let (status, row) = folder.path(12, PathReceipt::new(Some(file.clone()), None))?;
    assert_eq!(status, Status::Success, "{row:?}");
    let (status, row) = folder.path(12, PathReceipt::new(None, Some(file)))?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(row.get("receipt_rechecked"), Some(&Json::Bool(true)));
    assert_eq!(text(&row, "layout"), "invariant:TypeOK", "{row:?}");
    Ok(())
}

/// `Small` looks like a type invariant, but the counter leaves it.
const TIGHT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 5
Small == x \in 0..2
====
";

#[test]
fn a_state_outside_the_chosen_layout_is_found_over_an_inferred_one() -> Checked {
    let folder = Folder::new("tight", TIGHT, &format!("{CFG}INVARIANT Small\n"))?;
    let core = folder.core()?;
    assert_eq!(
        core["verdict"].as_str(),
        Some("invariant-violation"),
        "{core}"
    );
    let length = core["counterexample"]["trace"]["states"]
        .as_array()
        .ok_or("no Core word")?
        .len();
    let (status, row) = folder.path(4, PathReceipt::default())?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(text(&row, "layout"), "inferred", "{row:?}");
    assert_eq!(
        row.get("path_depth"),
        Some(&Json::from(u64::try_from(length)? - 1)),
        "{core}"
    );
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()
}
