//! Symbolic paths with `f \in [S -> Nat]` and `f \in [S -> Int]`, as in
//! `APSpanTree`'s `dist \in [Nodes -> Nat]`, and with `Integers`
//! comparisons as action guards: every answer is Core's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-nat-function-space-{name}-{}",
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

/// Distances that shrink along neighbors, as in `SpanTree`.
const DISTANCES: &str = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE dist
Nodes == {1, 2, 3}
Nbrs(n) == {m \in Nodes : m = n + 1 \/ n = m + 1}
TypeOK == dist \in [Nodes -> Nat]
Init == dist = [n \in Nodes |-> IF n = 1 THEN 0 ELSE 3]
Next == \E n \in Nodes : \E m \in Nbrs(n) :
          /\ dist[m] < 1 + dist[n]
          /\ \E d \in (dist[m] + 1)..(dist[n] - 1) : dist' = [dist EXCEPT ![n] = d]
Far == dist[3] # 2
Narrow == dist \notin [Nodes -> 1..3] /\ dist \notin [{1, 2} -> Nat]
====
";

/// A counter pair that goes negative.
const DOWN: &str = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE dist
Init == dist = [n \in {1, 2} |-> 0]
Next == \E n \in {1, 2} : dist[n] > 0 - 2 /\ dist' = [dist EXCEPT ![n] = dist[n] - 1]
Typed == dist \in [{1, 2} -> Int]
Natural == dist \in [{1, 2} -> Nat]
====
";

#[test]
fn integer_function_sets_agree_with_core() -> Checked {
    let folder = Folder::new("agree")?;
    // `Far` fails after two steps and `Natural` after one; the others hold.
    // Every distance behavior stops after three steps, every counter one
    // after four.
    for (module, invariants, bound) in [
        (DISTANCES, "TypeOK Far", 3),
        (DISTANCES, "TypeOK Narrow", 3),
        (DOWN, "Typed", 4),
        (DOWN, "Natural", 4),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(module, &cfg, bound)?;
    }
    Ok(())
}

/// Each `Integers` comparison as an action guard, on a counter that goes
/// negative.
const GUARDS: &str = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x <= 0 - 1 /\ x >= 0 - 2 /\ x' = x - 2
        \/ x > 1 /\ x' = x - 3
        \/ x >= 0 - 3 /\ x # 0 - 3 /\ x' = x - 1
Bounded == x \in (0 - 4)..2
Never == x # 0 - 2
====
";

#[test]
fn integers_comparisons_guard_actions_as_in_core() -> Checked {
    let folder = Folder::new("guards")?;
    // `Never` fails; `Bounded` holds on every path of six steps.
    for invariant in ["Bounded", "Never"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariant}\n");
        folder.agrees_with_core(GUARDS, &cfg, 6)?;
    }
    Ok(())
}

/// Membership in nested function sets and in filters over `Nat` and `Int`,
/// on the counter pair that goes negative.
const NESTED: &str = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE dist
Init == dist = [n \in {1, 2} |-> 0]
Next == \E n \in {1, 2} : dist[n] > 0 - 2 /\ dist' = [dist EXCEPT ![n] = dist[n] - 1]
Rows == [k \in {1, 2} |-> dist]
NestedInt == Rows \in [{1, 2} -> [{1, 2} -> Int]]
NestedNat == Rows \in [{1, 2} -> [{1, 2} -> Nat]]
Above == dist \in [{1, 2} -> {n \in Int : n > 0 - 2}]
NotNat == dist[1] \notin {n \in Nat : n < 5} => dist[1] < 0
====
";

#[test]
fn nested_and_filtered_integer_sets_agree_with_core() -> Checked {
    let folder = Folder::new("nested")?;
    // `NestedNat` fails after one step and `Above` after two; `NestedInt`
    // and `NotNat` hold on every path of four steps.
    for invariant in ["NestedInt", "NestedNat", "Above", "NotNat"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(NESTED, &cfg, 4)?;
    }
    Ok(())
}

#[test]
fn a_scalar_where_a_function_set_expects_a_function_is_refused() -> Checked {
    let folder = Folder::new("scalar")?;
    let module = NESTED.replace(
        "NotNat ==",
        "Scalar == dist[1] \\in [{1, 2} -> [{1, 2} -> Nat]]\nNotNat ==",
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Scalar\nCHECK_DEADLOCK FALSE\n";
    let (status, row) = folder.check(&module, cfg, 4)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        text(&row, "reason").contains("function-space element kind"),
        "{row:?}"
    );
    Ok(())
}

/// `Nat \ {0}` and the like in `ASSUME`, an invariant and a function set,
/// as in `EWD840` and `Barriers`.
#[test]
fn membership_in_a_difference_from_nat_agrees_with_core() -> Checked {
    let folder = Folder::new("difference")?;
    let module = |invariant: &str| {
        format!(
            "---- MODULE Model ----
EXTENDS Integers
CONSTANT N
ASSUME N \\in Nat \\ {{0}}
VARIABLES x, f
Init == x = 0 /\\ f = [i \\in 1..2 |-> 1]
Next == x < N /\\ x' = x + 1 /\\ f' = f
Inv == {invariant}
====
"
        )
    };
    let cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // The depth of the violation, as pinned TLC reports it; Core refuses
    // some of these differences.
    for (invariant, violated_at) in [
        ("x \\in Nat \\ {4}", None),
        ("x \\in Nat \\ {2}", Some(2)),
        ("x \\notin Int \\ Nat", None),
        ("f \\in [1..2 -> Nat \\ {0}]", None),
        ("x \\in (Nat \\ {1}) \\ {0}", Some(0)),
    ] {
        let (status, row) = folder.check(&module(invariant), cfg, 3)?;
        if let Some(steps) = violated_at {
            assert_eq!(status, Status::Violation, "{invariant}: {row:?}");
            assert_eq!(depth(&row), Some(steps), "{invariant}");
            folder.replay()?;
        } else {
            assert_eq!(status, Status::Success, "{invariant}: {row:?}");
            assert_eq!(text(&row, "verdict"), "bounded-safe", "{invariant}");
        }
    }
    Ok(())
}
