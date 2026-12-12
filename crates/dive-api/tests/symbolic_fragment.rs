//! The symbolic fragment against Core: each model is checked by Core and by
//! `symbolic-path`, and the answers must agree. A Core violation is a
//! symbolic violation of the same invariant at the same depth whose word
//! replays independently; a Core success is a bounded-safe answer.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-fragment-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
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

/// Core's answer: the violated invariant and the depth of its trace, or
/// `None` when every reachable state satisfies the invariants.
fn core(module: &Path, config: &Path) -> Result<Option<(String, usize)>, String> {
    let request = dive_api::CheckRequest {
        file: module.to_path_buf(),
        config: Some(config.to_path_buf()),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    let report = dive_api::check_file(&request)
        .map_err(|error| error.to_string())?
        .to_json();
    match report["verdict"].as_str() {
        Some("success") => Ok(None),
        Some("invariant-violation") => {
            let states = report["counterexample"]["trace"]["states"]
                .as_array()
                .map_or(0, Vec::len);
            let name = report["property"].as_str().unwrap_or_default().to_owned();
            Ok(Some((name, states.saturating_sub(1))))
        }
        other => Err(format!("Core: {other:?}: {report}")),
    }
}

/// Checks `module` with `cfg` in Core and in `symbolic-path` at `bound`,
/// with `TypeOK` as the layout, and requires the same answer.
fn agree(name: &str, module: &str, cfg: &str, bound: u32) -> Checked {
    let folder = Folder::new(name)?;
    let (tla, config, word) = (
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        folder.file("word.json"),
    );
    std::fs::write(&tla, module)?;
    std::fs::write(&config, cfg)?;
    let expected = core(&tla, &config)?;
    let mut request = CheckRequest::new(
        tla.clone(),
        config.clone(),
        Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
    );
    request.type_invariant = Some("TypeOK".to_owned());
    request.trace = Some(word.clone());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("{name}: no row: {outcome:?}").into());
    };
    let row = rows.pop().ok_or("no row")?;
    match expected {
        None => {
            assert_eq!(status, Status::Success, "{name}: {row:?}");
            assert_eq!(
                row.get("verdict").and_then(Json::as_str),
                Some("bounded-safe"),
                "{name}: {row:?}"
            );
        }
        Some((property, depth)) => {
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            let found = row
                .get("path_depth")
                .and_then(Json::as_int)
                .and_then(|d| usize::try_from(d).ok());
            assert_eq!(found, Some(depth), "{name}: {row:?}");
            let ending = row
                .get("ending")
                .and_then(|e| e.get("name"))
                .and_then(Json::as_str);
            assert_eq!(ending, Some(property.as_str()), "{name}: {row:?}");
            let text = std::fs::read_to_string(&word)?;
            let replayed = json(&serde_json::from_str(&text)?);
            symbolic::validate_trace(&Revision::new(tla, config), &replayed, Replay::Tlc)?;
        }
    }
    Ok(())
}

/// `BOOLEAN` in the layout, in `Init`, in a step and under quantifiers.
const FLAGS: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES b, n
Init == b \in BOOLEAN /\ n = 0
Next == \/ b = TRUE /\ n' = (n + 1) % 4 /\ \E v \in BOOLEAN : b' = v
        \/ b = FALSE /\ b' = TRUE /\ n' = n
TypeOK == b \in BOOLEAN /\ n \in 0..3
Safe == ~(n = 2 /\ ~b)
Some == \E v \in BOOLEAN : v = b
====
";

#[test]
fn boolean_is_the_set_of_both_truth_values() -> Checked {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Some Safe\n";
    agree("flags", FLAGS, cfg, 6)?;
    agree(
        "flags-hold",
        FLAGS,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Some\n",
        6,
    )
}
