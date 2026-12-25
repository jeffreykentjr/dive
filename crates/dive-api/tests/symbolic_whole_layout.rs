//! The layout of the whole-model symbolic routes without `--type-invariant`
//! or a `TypeInvariant` operator (#1820).
//!
//! The search, compiled and occupancy routes read the first configured
//! invariant, in configuration order, that declares a finite bound for every
//! state variable; with none, they refuse as before. An invariant chosen this
//! way is still a property: a reachable state outside it is Core's violation,
//! with a replayed word, or a named refusal, never a dropped state. Finite
//! induction reads no layout invariant and answers the same models as Core
//! too.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, ProofKey, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    /// A folder holding `Model.tla` and the configuration `Model.cfg`.
    fn new(name: &str, module: &str, cfg: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-whole-layout-{name}-{}", std::process::id()));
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

    /// The last row of `request`.
    fn run(&self, mut request: CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        request.proof_key = ProofKey::None;
        request.trace = Some(self.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }

    /// `strategy` on `Model.cfg`.
    fn check(&self, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        self.run(CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            strategy,
        ))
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

    /// `strategy` gives Core's verdict, with an independently replayed word
    /// for a violation, or refuses by name.
    fn core_or_refusal(&self, strategy: Strategy) -> Checked {
        let name = strategy.name();
        let core = self.core()?;
        let (status, row) = self.check(strategy)?;
        if status == Status::Unsupported {
            assert!(!text(&row, "reason").is_empty(), "{name}: {row:?}");
            return Ok(());
        }
        match core["verdict"].as_str() {
            Some("success") => assert_eq!(status, Status::Success, "{name}: {row:?}"),
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{name}: {row:?}");
                let text = std::fs::read_to_string(self.file("word.json"))?;
                let word = json(&serde_json::from_str(&text)?);
                let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
                symbolic::validate_trace(&revision, &word, symbolic::Replay::Default)?;
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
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

fn text(row: &Row, key: &str) -> String {
    row.get(key)
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// A counter that stops at 20, with invariants of several shapes.
const COUNT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 20 /\ x' = x + 1
Safe == x <= 20
Unbounded == x \in Nat
Wide == x \in 0..30
TypeOK == x \in 0..20
====
";

#[test]
fn the_first_invariant_that_declares_a_layout_is_the_layout() -> Checked {
    for (invariants, layout) in [
        ("Safe TypeOK", "invariant:TypeOK"),
        ("Safe Unbounded Wide TypeOK", "invariant:Wide"),
    ] {
        let folder = Folder::new("count", COUNT, &format!("{CFG}INVARIANT {invariants}\n"))?;
        let core = folder.core()?;
        let (status, row) = folder.check(Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "layout"), layout, "{row:?}");
        for key in ["distinct", "generated", "depth"] {
            let expected = core["statistics"][key].as_u64().map(Json::from);
            assert_eq!(row.get(key), expected.as_ref(), "{key}: {core}");
        }
    }
    Ok(())
}

#[test]
fn without_one_the_layout_is_inferred() -> Checked {
    let folder = Folder::new(
        "count-safe",
        COUNT,
        &format!("{CFG}INVARIANT Safe Unbounded\n"),
    )?;
    let (status, row) = folder.check(Strategy::Symbolic)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "layout"), "inferred", "{row:?}");
    let core = folder.core()?;
    for key in ["distinct", "generated", "depth"] {
        let expected = core["statistics"][key].as_u64().map(Json::from);
        assert_eq!(row.get(key), expected.as_ref(), "{key}: {core}");
    }
    Ok(())
}

#[test]
fn a_named_type_invariant_is_read_as_before() -> Checked {
    let module = COUNT.replace("TypeOK ==", "TypeInvariant ==");
    let folder = Folder::new(
        "count-named",
        &module,
        &format!("{CFG}INVARIANT Wide TypeInvariant\n"),
    )?;
    let (status, row) = folder.check(Strategy::Symbolic)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(row.get("layout"), None, "{row:?}");
    Ok(())
}

/// `Small` declares a layout, but the counter leaves it at depth 3.
const TIGHT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 5
Small == x \in 0..2
====
";

#[test]
fn a_state_outside_the_chosen_layout_is_never_dropped() -> Checked {
    let folder = Folder::new("tight", TIGHT, &format!("{CFG}INVARIANT Small\n"))?;
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::FiniteInduction,
    ] {
        folder.core_or_refusal(strategy)?;
    }
    Ok(())
}

/// A table of machines; `Kinds` declares its type, and the machines it
/// lets break leave it.
const MACHINES: &str = r#"---- MODULE Model ----
CONSTANT Ids
VARIABLE mode
Kinds == mode \in [Ids -> {"off", "on"}]
Init == mode = [i \in Ids |-> "off"]
Next == \E i \in Ids : mode' = [mode EXCEPT ![i] = IF @ = "on" THEN "broken" ELSE "on"]
SomeOff == \E i \in Ids : mode[i] = "off"
====
"#;

#[test]
fn a_table_outside_the_chosen_type_is_never_dropped() -> Checked {
    let cfg = "CONSTANT Ids = {a, b}\nINIT Init\nNEXT Next\nINVARIANTS SomeOff Kinds\nCHECK_DEADLOCK FALSE\n";
    let folder = Folder::new("machines", MACHINES, cfg)?;
    for strategy in [
        Strategy::occupancy(None),
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::FiniteInduction,
    ] {
        folder.core_or_refusal(strategy)?;
    }
    Ok(())
}

#[test]
fn the_occupancy_table_type_is_chosen_in_configuration_order() -> Checked {
    let module = MACHINES.replace(r#"IF @ = "on" THEN "broken" ELSE "on""#, r#""on""#);
    let cfg = "CONSTANT Ids = {a, b}\nINIT Init\nNEXT Next\nINVARIANTS SomeOff Kinds\nCHECK_DEADLOCK FALSE\n";
    let folder = Folder::new("machines-on", &module, cfg)?;
    let core = folder.core()?;
    assert_eq!(
        core["verdict"].as_str(),
        Some("invariant-violation"),
        "{core}"
    );
    let (status, row) = folder.check(Strategy::occupancy(None))?;
    assert_eq!(status, Status::Violation, "{row:?}");
    folder.core_or_refusal(Strategy::occupancy(None))
}

/// Every candidate table type stops on `Deep`'s nesting while its
/// invariants are read: the choice passes over each, as the Python engine's
/// `RecursionError` does, and none is left. A named table type still stops.
#[test]
fn a_candidate_past_the_nesting_limit_is_passed_over() -> Checked {
    let deep = format!(
        "Deep == {}(\\E i \\in Ids : mode[i] = \"off\")\n====",
        "~".repeat(600)
    );
    let module = MACHINES
        .replace(r#"IF @ = "on" THEN "broken" ELSE "on""#, r#""on""#)
        .replace("====", &deep);
    let cfg = "CONSTANT Ids = {a, b}\nINIT Init\nNEXT Next\nINVARIANTS Kinds SomeOff Deep\nCHECK_DEADLOCK FALSE\n";
    let folder = Folder::new("machines-deep", &module, cfg)?;
    let (status, row) = folder.check(Strategy::occupancy(None))?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "expected a configured table type invariant named TypeInvariant",
        "{row:?}"
    );
    let mut named = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::occupancy(None),
    );
    named.type_invariant = Some("Kinds".to_owned());
    let (status, row) = folder.run(named)?;
    assert_eq!(status, Status::Stopped, "{row:?}");
    Ok(())
}
