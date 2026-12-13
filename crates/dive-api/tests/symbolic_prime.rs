//! Symbolic paths through `e'` on an expression, as in
//! `APSyncTerminationDetection`'s `terminationDetected' \in {terminationDetected,
//! terminated'}`: each state read is the successor's as far as the conjuncts
//! to its left have assigned it, and every answer is Core's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-prime-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// Writes `Model.tla` and `Model.cfg` and checks paths of up to `bound`
    /// steps.
    fn check(
        &self,
        module: &str,
        cfg: &str,
        bound: u32,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        std::fs::write(self.file("Model.tla"), module)?;
        std::fs::write(self.file("Model.cfg"), cfg)?;
        let _ = std::fs::remove_file(self.file("word.json"));
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        );
        request.trace = Some(self.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        let row = rows.pop().ok_or("no row")?;
        Ok((status, row))
    }

    /// Core's report on the files [`Self::check`] wrote, at one worker.
    fn core(&self) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
        let request = dive_api::CheckRequest {
            file: self.file("Model.tla"),
            config: Some(self.file("Model.cfg")),
            workers: Some(1),
            ..dive_api::CheckRequest::default()
        };
        Ok(dive_api::check_file(&request)?.to_json())
    }

    /// Replays the written word against the model, independently of the
    /// check.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Default)?;
        Ok(())
    }

    /// Checks `module` both ways: a violation where Core finds one, at
    /// Core's depth and with a word that replays; bounded-safe otherwise.
    fn agrees_with_core(&self, module: &str, cfg: &str, bound: u32) -> Checked {
        let (status, row) = self.check(module, cfg, bound)?;
        let core = self.core()?;
        match core["verdict"].as_str() {
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{row:?}");
                let length = core["counterexample"]["trace"]["states"]
                    .as_array()
                    .ok_or("no Core word")?
                    .len();
                assert_eq!(depth(&row), Some(i64::try_from(length)? - 1), "{core}");
                assert_eq!(ending(&row), core["property"].as_str().unwrap_or_default());
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                self.replay()?;
            }
            Some("success") => {
                assert_eq!(status, Status::Success, "{row:?}");
                assert_eq!(text(&row, "verdict"), "bounded-safe");
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        }
        Ok(())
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

fn text(row: &Row, key: &str) -> String {
    row.get(key)
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

fn depth(row: &Row) -> Option<i64> {
    row.get("path_depth")
        .and_then(Json::as_int)
        .and_then(|d| i64::try_from(d).ok())
}

fn ending(row: &Row) -> String {
    row.get("ending")
        .and_then(|e| e.get("name"))
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// Termination detection on two nodes, after `SyncTerminationDetection`;
/// its guards are comparisons.
const SYNC: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES active, done
Node == {1, 2}
terminated == \A n \in Node : ~active[n]
TypeOK == active \in [Node -> BOOLEAN] /\ done \in BOOLEAN
Init == active \in [Node -> BOOLEAN] /\ done \in {FALSE, terminated}
Stop(i) == /\ active[i] = TRUE
           /\ active' = [active EXCEPT ![i] = FALSE]
           /\ done' \in {done, terminated'}
Wake(i, j) == active[i] = TRUE /\ active' = [active EXCEPT ![j] = TRUE] /\ UNCHANGED done
Detect == active[1] = FALSE /\ active[2] = FALSE /\ done' = TRUE /\ UNCHANGED active
Next == Detect \/ \E i \in Node : Stop(i) \/ \E j \in Node : Wake(i, j)
Correct == done => terminated
Never == ~done
====
";

/// A primed definition read after its variables are assigned in a
/// different order by each action.
const ORDER: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y, z
D == (x + y) % 3
Dx == x
Typed == x \in 0..2 /\ y \in 0..2 /\ z \in 0..2
Init == x = 0 /\ y = 0 /\ z = 0
A == x' = (x + 1) % 3 /\ y' = y /\ z' = D'
B == y' = (y + 1) % 3 /\ x' = x /\ z' = D'
C == x' = (x + 2) % 3 /\ z' = Dx' /\ y' = y
Next == A \/ B \/ C
Lag == z = (x + y) % 3 \/ z = x
Never == z # 2
====
";

#[test]
fn a_primed_expression_agrees_with_core() -> Checked {
    let folder = Folder::new("agree")?;
    // `Never` fails in both models; `Correct` and `Lag` hold on every
    // path of five steps.
    for (module, invariants) in [
        (SYNC, "TypeOK Correct"),
        (SYNC, "TypeOK Never"),
        (ORDER, "Typed Lag"),
        (ORDER, "Typed Never"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(module, &cfg, 5)?;
    }
    Ok(())
}
