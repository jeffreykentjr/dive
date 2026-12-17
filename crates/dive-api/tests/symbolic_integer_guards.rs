//! An `Integers` comparison as an arm of a disjunction in action position,
//! as in the Examples `MissionariesAndCannibals`'s
//! `IsSafe(S) == \/ S \subseteq Cannibals \/ Cardinality(..) =< Cardinality(..)`
//! under `EXTENDS Integers`. `Integers` extends `Naturals`, so its `=<`,
//! `<`, `>=` and `>` are the same operators over every integer, negative
//! ones included, and each arm is one Boolean test. Every answer is Core's,
//! on symbolic paths and both exhaustive strategies. The differential ladder
//! compares the same models with the Python engine
//! (`scripts/symbolic/differential/corpus/FIX1560i.toml`).

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// Past the depth of every model's state graph.
const BOUND: u32 = 7;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-integer-guards-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// Writes `Model.tla` and a `Model.cfg` checking `TypeInvariant` and
    /// `invariant`.
    fn write(&self, module: &str, invariant: &str) -> std::io::Result<()> {
        std::fs::write(self.file("Model.tla"), module)?;
        std::fs::write(
            self.file("Model.cfg"),
            format!(
                "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"
            ),
        )
    }

    fn run(&self, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let _ = std::fs::remove_file(self.file("word.json"));
        let mut request =
            CheckRequest::new(self.file("Model.tla"), self.file("Model.cfg"), strategy);
        request.trace = Some(self.file("word.json"));
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }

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

    /// Checks `module` with `invariant` on a symbolic path and with both
    /// exhaustive strategies: Core's violation at Core's depth with a word
    /// that replays, or no violation where Core finds none.
    fn agrees_with_core(&self, module: &str, invariant: &str) -> Checked {
        self.write(module, invariant)?;
        let core = self.core()?;
        let violated = match core["verdict"].as_str() {
            Some("invariant-violation") => true,
            Some("success") => false,
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        };
        for strategy in [
            Strategy::symbolic_path(vec![BOUND], None, PathReceipt::default()),
            Strategy::Symbolic,
            Strategy::compiled(1),
        ] {
            let name = strategy.name();
            let (status, row) = self.run(strategy)?;
            if violated {
                assert_eq!(status, Status::Violation, "{invariant} {name}: {row:?}");
                let length = core["counterexample"]["trace"]["states"]
                    .as_array()
                    .ok_or("no Core word")?
                    .len();
                assert_eq!(
                    depth(&row),
                    Some(i64::try_from(length)?),
                    "{invariant} {name}: {core}"
                );
                assert_eq!(ending(&row), core["property"].as_str().unwrap_or_default());
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                self.replay()?;
            } else {
                assert_eq!(status, Status::Success, "{invariant} {name}: {row:?}");
                if name == "symbolic" {
                    // TLC's generated count follows the witnesses: one per
                    // disjunct that holds while variables remain unassigned.
                    for key in ["distinct", "generated", "depth"] {
                        let expected = core["statistics"][key]
                            .as_u64()
                            .map(Json::from)
                            .ok_or_else(|| format!("no {key} in {core}"))?;
                        assert_eq!(row.get(key), Some(&expected), "{invariant} {key}: {row:?}");
                    }
                }
            }
        }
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

/// The number of states of the row's word.
fn depth(row: &Row) -> Option<i64> {
    row.get("depth")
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

/// A counter on `0..5` that steps while `\/ x = 5 \/ x =< 3` holds, so it
/// stops at 4; `Safe` puts the same disjunction behind an operator call.
const COUNTER: &str = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..5
Safe(v) == \/ v = 5 \/ v =< 3
Called == x' = (x + 1) % 6 /\ Safe(x)
Init == x = 0
Next == /\ \/ x = 5 \/ x =< 3
        /\ x' = (x + 1) % 6
Below4 == x < 4
Below5 == x < 5
====
";

/// `IsSafe`'s shape: a subset test or a comparison of cardinalities.
const CARDINALITY: &str = r"---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..5
IsSafe(S) == \/ S \subseteq {1}
             \/ Cardinality(S \cap {2}) =< Cardinality(S \cap {3})
Init == x = 0
Next == /\ IsSafe({x})
        /\ x' = (x + 1) % 6
Below2 == x < 2
Below3 == x < 3
====
";

/// A counter over negative values that steps from `from` by `step` while
/// `guard` holds, and wraps at the ends of `-3..3`.
fn negative(from: i32, step: i32, guard: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in -3..3
Init == x = {from}
Next == /\ {guard}
        /\ x' = IF x + ({step}) \in -3..3 THEN x + ({step}) ELSE {from}
Negative == x < 0
Above == x > -1
====
"
    )
}

#[test]
fn an_integers_comparison_in_a_disjunct_agrees_with_core() -> Checked {
    let folder = Folder::new("counter")?;
    // `Below4` fails at x = 4 after four steps; `Below5` holds, since the
    // guard stops the counter at 4.
    folder.agrees_with_core(COUNTER, "Below4")?;
    folder.agrees_with_core(COUNTER, "Below5")?;
    let called = COUNTER.replace(
        "Next == /\\ \\/ x = 5 \\/ x =< 3\n        /\\ x' = (x + 1) % 6\n",
        "Next == Called\n",
    );
    assert_ne!(called, COUNTER);
    folder.agrees_with_core(&called, "Below4")?;
    folder.agrees_with_core(&called, "Below5")?;
    // {0} and {1} are safe and {2} is not, so x stops at 2. Both of
    // `IsSafe`'s arms hold at {1}, which counts two witnesses.
    folder.agrees_with_core(CARDINALITY, "Below2")?;
    folder.agrees_with_core(CARDINALITY, "Below3")?;
    Ok(())
}

#[test]
fn integers_comparisons_hold_over_negative_values() -> Checked {
    let folder = Folder::new("negative")?;
    // Up from -3: `=<` lets x reach 0, `<` stops it at -1.
    folder.agrees_with_core(&negative(-3, 1, r"\/ x = 3 \/ x =< -1"), "Negative")?;
    folder.agrees_with_core(&negative(-3, 1, r"\/ x = 3 \/ x < -1"), "Negative")?;
    // Down from 3: `>=` lets x reach -1, `>` stops it at 0.
    folder.agrees_with_core(&negative(3, -1, r"\/ x = -3 \/ x >= 0"), "Above")?;
    folder.agrees_with_core(&negative(3, -1, r"\/ x = -3 \/ x > 0"), "Above")?;
    Ok(())
}

/// A counter on `0..1` whose step is guarded by `guard`, with `defs` above
/// `Next`.
fn counted(defs: &str, guard: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
{defs}
Next == /\ {guard}
        /\ x' = (x + 1) % 2
Holds == x \in 0..1
====
"
    )
}

#[test]
fn overlapping_arms_count_as_tlc_walks_them() -> Checked {
    let folder = Folder::new("overlap")?;
    // Pinned TLC at one worker, generated states: both arms of an inline
    // disjunction and of an operator body over its parameters are walked
    // (5, and 4 where only `{}` makes both hold); a constant definition
    // without arguments is evaluated once and read as one value (3).
    for (defs, guard) in [
        ("", r"\/ TRUE \/ TRUE"),
        (r"C == TRUE \/ TRUE", "C"),
        (r"Ok(v) == \/ v \subseteq {1} \/ v = {}", "Ok({})"),
        (
            r"Ok(v) == \/ v \subseteq {1} \/ v = {}",
            "Ok(IF x = 0 THEN {} ELSE {1})",
        ),
        (
            "D == {}\nOk(v) == \\/ v \\subseteq {1} \\/ v = {}\nC == Ok(D)",
            "C",
        ),
    ] {
        folder.agrees_with_core(&counted(defs, guard), "Holds")?;
    }
    Ok(())
}

#[test]
fn a_constant_guard_that_is_not_boolean_or_fails_is_never_false() -> Checked {
    let folder = Folder::new("constant-error")?;
    for (defs, guard) in [("C == 3", "C"), (r"C == (CHOOSE n \in {} : TRUE) = 1", "C")] {
        folder.write(&counted(defs, guard), "Holds")?;
        let core = folder.core()?;
        assert_ne!(core["verdict"], "success", "{defs}: {core}");
        for strategy in [
            Strategy::symbolic_path(vec![BOUND], None, PathReceipt::default()),
            Strategy::Symbolic,
            Strategy::compiled(1),
        ] {
            let name = strategy.name();
            let (status, row) = folder.run(strategy)?;
            // Refused by name, or Core's error: never a verdict that reads
            // the guard as FALSE.
            match status {
                Status::Unsupported => {
                    assert!(row.get("reason").is_some(), "{defs} {name}: {row:?}");
                }
                Status::Violation => {
                    assert_ne!(ending(&row), "Holds", "{defs} {name}: {row:?}");
                }
                other => return Err(format!("{defs} {name}: {other:?} {row:?}").into()),
            }
        }
    }
    Ok(())
}
