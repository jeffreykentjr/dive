//! Symbolic paths through operators passed as arguments, as in
//! `APCigaretteSmokers`'s `ChooseOne(S, P(_))` called with a `LAMBDA`: an
//! operator argument is passed by name, and every answer is Core's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-operator-arguments-{name}-{}",
            std::process::id()
        ));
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

/// A named definition and a `LAMBDA` passed as operator arguments: passed
/// on from one operator to another (`F(P)` calls `G(P)`), and one parameter
/// applied twice in one body.
const OPERATORS: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..4
Inc(n) == (n + 1) % 5
Twice(P(_), v) == P(P(v))
G(Q(_), v) == Q(v) /\ Q(v + 1)
F(P(_), v) == G(P, v)
Init == x = 0
Next == x' = Inc(x)
Small == F(LAMBDA n : n < 5, x)
Ahead == Twice(Inc, x) # 3
Wraps == Twice(Inc, x) \in 0..4
====
";

/// An operator argument that reads a primed variable inside an action: a
/// guard on `y'` after each assignment of `y'`, which keeps only `y' = x'`.
const PRIMED: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeInvariant == x \in 0..3 /\ y \in 0..3
Holds(P(_), v) == P(v)
Init == x = 0 /\ y = 0
Next == /\ x' = (x + 1) % 4
        /\ \/ y' = x
           \/ y' = (x + 1) % 4
        /\ Holds(LAMBDA v : y' # v, x)
Same == y = x
Low == x < 3
====
";

#[test]
fn operator_arguments_agree_with_core() -> Checked {
    let folder = Folder::new("agree")?;
    // `Small` fails at `x = 4` (`G` applies `P` to `x + 1`), `Ahead` at
    // `x = 1` and `Low` at `x = 3`; `Wraps` and `Same` hold (the guard rules out `y' = x`).
    for (module, invariants) in [
        (OPERATORS, "TypeInvariant Wraps"),
        (OPERATORS, "TypeInvariant Small"),
        (OPERATORS, "TypeInvariant Ahead"),
        (PRIMED, "TypeInvariant Same"),
        (PRIMED, "TypeInvariant Low"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(module, &cfg, 5)?;
    }
    Ok(())
}

#[test]
fn a_captured_lambda_and_a_builtin_argument_are_refused() -> Checked {
    let folder = Folder::new("refused")?;
    // A `LAMBDA` that reads a bound variable of the frame of its use, and a
    // built-in operator passed as an argument, are refused by name.
    for (definition, reason) in [
        (
            "Capture == \\A k \\in 0..1 : F(LAMBDA n : n # k + 7, x)",
            "captured local",
        ),
        (
            "Pair(B(_, _)) == B({x}, {2})\nCapture == Pair(\\cup) # {}",
            "operator argument",
        ),
    ] {
        let module = OPERATORS.replace("====", &format!("{definition}\n===="));
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Capture\nCHECK_DEADLOCK FALSE\n";
        let (status, row) = folder.check(&module, cfg, 5)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert!(text(&row, "reason").contains(reason), "{row:?}");
    }
    Ok(())
}
