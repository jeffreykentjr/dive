//! Symbolic paths through `f[x]` whose index `x` depends on the state, as
//! in `APMissionariesAndCannibals`'s `who_is_on_bank[bank_of_boat]`: every
//! answer is Core's. An index value outside the domain is a partial
//! operator (#1773): read where TLC applies `f`, and refused by name only
//! where a checked state reaches it.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-state-index-{name}-{}", std::process::id()));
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

    /// Writes `Model.tla` and `Model.cfg` and checks the whole model with
    /// `strategy`.
    fn exact(
        &self,
        module: &str,
        cfg: &str,
        strategy: Strategy,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        std::fs::write(self.file("Model.tla"), module)?;
        std::fs::write(self.file("Model.cfg"), cfg)?;
        let mut request =
            CheckRequest::new(self.file("Model.tla"), self.file("Model.cfg"), strategy);
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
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

/// A boat that carries one person at a time between banks; the people on
/// its bank are read through the boat's position.
const BANKS: &str = r#"---- MODULE Model ----
EXTENDS Naturals
VARIABLES boat, who
Banks == {"E", "W"}
People == {"a", "b"}
Other(b) == IF b = "E" THEN "W" ELSE "E"
TypeOK == boat \in Banks /\ who \in [Banks -> SUBSET People]
Init == boat = "E" /\ who = [b \in Banks |-> IF b = "E" THEN People ELSE {}]
Next == \E p \in People :
          /\ p \in who[boat]
          /\ who' = [b \in Banks |-> IF b = boat THEN who[b] \ {p} ELSE who[b] \cup {p}]
          /\ boat' = Other(boat)
Kept == who[boat] \cup who[Other(boat)] = People
Crossed == ~(boat = "W" /\ who["W"] = {"b"})
====
"#;

/// A set that moves round a ring, read at the moving position.
const RING: &str = r#"---- MODULE Model ----
EXTENDS Naturals
VARIABLES at, who
TypeOK == at \in 1..3 /\ who \in [1..3 -> SUBSET {"a"}]
Init == at = 1 /\ who = [i \in 1..3 |-> IF i = 1 THEN {"a"} ELSE {}]
Next == /\ at' = (at % 3) + 1
        /\ who' = [i \in 1..3 |-> IF i = (at % 3) + 1 THEN who[at] ELSE {}]
Held == who[at] = {"a"}
Late == at # 3 \/ "a" \notin who[at]
====
"#;

#[test]
fn a_state_dependent_index_agrees_with_core() -> Checked {
    let folder = Folder::new("agree")?;
    // `Crossed` fails after one crossing and `Late` after two steps;
    // `Kept` and `Held` hold on every path of five steps.
    for (module, invariants) in [
        (BANKS, "TypeOK Kept"),
        (BANKS, "TypeOK Crossed"),
        (RING, "TypeOK Held"),
        (RING, "TypeOK Late"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(module, &cfg, 5)?;
    }
    Ok(())
}

/// `Read` applies `f`, defined on `0..1`, at `x`, which the layout lets
/// range over `0..3`; `next` moves `x`.
fn guarded(next: &str, read: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, f
TypeInvariant == x \in 0..3 /\ f \in [0..1 -> 0..1]
Init == x = 0 /\ f = [i \in 0..1 |-> 0]
Next == {next} /\ UNCHANGED f
Read == {read}
====
"
    )
}

const GUARDED_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Read\n";

/// Every value of `x` in `0..3` is reached.
const AROUND: &str = r"x' = (x + 1) % 4";

/// Only `0..1` is reached.
const TOGGLE: &str = r"x' = (IF x = 0 THEN 1 ELSE 0)";

const OUTSIDE: &str = "index outside finite function domain";

/// The whole-model search gives Core's counts.
fn search_agrees_with_core(folder: &Folder, module: &str) -> Checked {
    let (status, row) = folder.exact(module, GUARDED_CFG, Strategy::Symbolic)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        let expected = core["statistics"][key].as_u64().map(Json::from);
        assert_eq!(row.get(key), expected.as_ref(), "{key}: {core}");
    }
    Ok(())
}

#[test]
fn a_guarded_read_outside_the_domain_agrees_with_core() -> Checked {
    let folder = Folder::new("guarded")?;
    for read in [
        r"IF x < 2 THEN f[x] = 0 ELSE TRUE",
        r"x >= 2 \/ f[x] = 0",
        r"x < 2 => f[x] = 0",
    ] {
        let module = guarded(AROUND, read);
        folder.agrees_with_core(&module, GUARDED_CFG, 5)?;
        search_agrees_with_core(&folder, &module)?;
    }
    Ok(())
}

#[test]
fn a_read_outside_the_domain_in_unreached_states_agrees_with_core() -> Checked {
    let folder = Folder::new("unreached")?;
    // `x \in {2, 3}` is legal and never reached; under `x >= 2` every
    // alternative of `x` is outside the domain.
    for read in [r"f[x] = 0", r"x >= 2 => f[x] = 0"] {
        let module = guarded(TOGGLE, read);
        folder.agrees_with_core(&module, GUARDED_CFG, 5)?;
        search_agrees_with_core(&folder, &module)?;
        let (status, row) = folder.exact(&module, GUARDED_CFG, Strategy::compiled(1))?;
        assert_eq!(status, Status::Success, "{read}: {row:?}");
        let core = folder.core()?;
        for key in ["distinct", "generated", "depth"] {
            let expected = core["statistics"][key].as_u64().map(Json::from);
            assert_eq!(row.get(key), expected.as_ref(), "{read} {key}: {core}");
        }
    }
    Ok(())
}

#[test]
fn a_reached_read_outside_the_domain_is_an_error() -> Checked {
    let folder = Folder::new("reached")?;
    for read in [r"f[x] = 0", r"x >= 2 => f[x] = 0", r"x < 3 => f[x] = 0"] {
        let module = guarded(AROUND, read);
        let (status, row) = folder.check(&module, GUARDED_CFG, 5)?;
        let core = folder.core()?;
        assert_eq!(core["verdict"], "evaluation-error", "{read}: {core}");
        crate::symbolic_golden::evaluation(status, &row, 76, true);
        assert_eq!(text(&row, "reason"), OUTSIDE, "{read}");
        let (status, row) = folder.exact(&module, GUARDED_CFG, Strategy::Symbolic)?;
        crate::symbolic_golden::evaluation(status, &row, 76, true);
        assert_eq!(text(&row, "reason"), OUTSIDE, "{read}");
        let (status, row) = folder.exact(&module, GUARDED_CFG, Strategy::compiled(1))?;
        crate::symbolic_golden::evaluation(status, &row, 76, true);
        assert_eq!(text(&row, "witness_strategy"), "core");
        assert_eq!(
            text(&row, "reason"),
            format!("compiled search with a partial operator that can fail: {OUTSIDE}"),
            "{read}"
        );
    }
    Ok(())
}

/// The guarded read over values whose symmetry the search uses. The proof
/// that swaps indices compares the relation on every legal state, where the
/// read is undefined, and refuses by name. The search then permutes values
/// over an inferred layout, and compares only the states that have the read.
const SYMMETRIC: &str = r"---- MODULE Model ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2
VARIABLES x, f
P == {p1, p2}
TypeInvariant == x \in 0..3 /\ f \in [0..1 -> SUBSET P]
Init == x = 0 /\ f = [i \in 0..1 |-> {}]
Next == x' = (IF x = 0 THEN 1 ELSE 0) /\ UNCHANGED f
Read == x >= 2 => f[x] = {}
Perms == Permutations(P)
====
";

#[test]
fn a_symmetric_search_with_an_unreached_read_agrees_with_core() -> Checked {
    let folder = Folder::new("symmetric")?;
    let cfg = format!("CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Perms\n{GUARDED_CFG}");
    let (status, row) = folder.exact(SYMMETRIC, &cfg, Strategy::Symbolic)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        let expected = core["statistics"][key].as_u64().map(Json::from);
        assert_eq!(row.get(key), expected.as_ref(), "{key}: {core}");
    }
    // An ablation keeps the declared layout, and its refusal.
    let mut request = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.ablation.order_by_path = true;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    assert!(
        matches!(outcome, Outcome::Done(Status::Unsupported)),
        "{outcome:?}"
    );
    let row = rows.pop().ok_or("no row")?;
    assert_eq!(
        text(&row, "reason"),
        format!("symmetry with a partial operator that can fail: {OUTSIDE}"),
        "{row:?}"
    );
    Ok(())
}

/// Where every alternative is outside the domain, the read stands for a
/// member of `f`, so a set-valued `f` is still compared as a set.
#[test]
fn an_unreached_set_valued_read_outside_the_domain_agrees_with_core() -> Checked {
    let folder = Folder::new("unreached-sets")?;
    let module = guarded(TOGGLE, r"x >= 2 => f[x] = {}")
        .replace(r"f \in [0..1 -> 0..1]", r"f \in [0..1 -> SUBSET {1}]")
        .replace(r"[i \in 0..1 |-> 0]", r"[i \in 0..1 |-> {}]");
    folder.agrees_with_core(&module, GUARDED_CFG, 5)?;
    search_agrees_with_core(&folder, &module)
}

/// The issue's model (#1774): `Inv` reads `f[x]` through the state's model
/// value `x`. Three model values leave padding codes unused; four fill
/// them. `Asym` names one value, so it is asymmetric on reachable states.
const PADDED: &str = r"---- MODULE Model ----
EXTENDS Naturals, TLC
CONSTANTS P, Preferred
VARIABLES x, f
TypeInvariant == x \in P /\ f \in [P -> 0..2]
Init == x \in P /\ f = [p \in P |-> 0]
Next == (\E p \in P : x' = p /\ UNCHANGED f)
     \/ (f[x] < 2 /\ f' = [p \in P |-> IF p = x THEN f[p] + 1 ELSE f[p]] /\ UNCHANGED x)
Sym == Permutations(P)
Inv == f[x] < 2 \/ \A p \in P : f[p] > 0
Asym == f[x] < 2 \/ x # Preferred
====
";

fn padded_cfg(values: &str, invariant: &str) -> String {
    format!(
        "CONSTANT P = {{{values}}}\nCONSTANT Preferred = p1\nSYMMETRY Sym\nINIT Init\nNEXT Next\n\
         INVARIANT TypeInvariant\nINVARIANT {invariant}\n"
    )
}

#[test]
fn a_symmetric_read_through_a_padded_model_value_index_agrees_with_core() -> Checked {
    let folder = Folder::new("padded")?;
    for values in ["p1, p2, p3", "p1, p2, p3, p4"] {
        let cfg = padded_cfg(values, "Inv");
        std::fs::write(folder.file("Model.tla"), PADDED)?;
        std::fs::write(folder.file("Model.cfg"), &cfg)?;
        let _ = std::fs::remove_file(folder.file("word.json"));
        let mut request = CheckRequest::new(
            folder.file("Model.tla"),
            folder.file("Model.cfg"),
            Strategy::Symbolic,
        );
        request.proof_key = ProofKey::None;
        request.trace = Some(folder.file("word.json"));
        let mut rows = Vec::new();
        let Outcome::Done(status) = symbolic::check(&request, &mut |row| rows.push(row.clone()))?
        else {
            return Err(format!("{values}: no row").into());
        };
        let row = rows.pop().ok_or("no row")?;
        let core = folder.core()?;
        assert_eq!(core["verdict"], "invariant-violation", "{values}: {core}");
        assert_eq!(core["property"], "Inv", "{values}: {core}");
        assert_eq!(status, Status::Violation, "{values}: {row:?}");
        assert_eq!(ending(&row), "Inv", "{values}: {row:?}");
        let expected = core["statistics"]["depth"].as_u64().map(Json::from);
        assert_eq!(row.get("depth"), expected.as_ref(), "{values}: {core}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{values}"
        );
        folder.replay()?;
    }
    Ok(())
}

#[test]
fn an_asymmetric_read_through_a_padded_model_value_index_is_refused() -> Checked {
    let folder = Folder::new("padded-asymmetric")?;
    for values in ["p1, p2, p3", "p1, p2, p3, p4"] {
        let (status, row) =
            folder.exact(PADDED, &padded_cfg(values, "Asym"), Strategy::Symbolic)?;
        assert_eq!(status, Status::Unsupported, "{values}: {row:?}");
        assert_eq!(
            text(&row, "reason"),
            "asymmetric Init, constraint or invariant",
            "{values}: {row:?}"
        );
    }
    Ok(())
}

/// Four possible initial witnesses form one class. Each unmarked index
/// enables two identical steps, and every class enables one stutter.
const MARKS: &str = r"---- MODULE Model ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f
TypeInvariant == f \in [P -> 0..1]
Init == \E p \in P : f = [i \in P |-> IF i = p THEN 1 ELSE 0]
Mark == \E p \in P : f[p] = 0 /\ f' = [f EXCEPT ![p] = 1]
Next == Mark \/ Mark \/ UNCHANGED f
Spare == \E p \in P : f[p] = 0
Sym == Permutations(P)
====
";

#[test]
fn index_classes_count_every_witness_and_check_excluded_successors() -> Checked {
    let folder = Folder::new("index-classes")?;
    let cfg = "CONSTANT P = {p1, p2, p3, p4}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT TypeInvariant\n";
    for (extra, classes) in [("", 4_u64), ("CONSTRAINT Spare\n", 3)] {
        let (status, row) = folder.exact(MARKS, &format!("{cfg}{extra}"), Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(row.get("distinct"), Some(&Json::from(classes)));
        assert_eq!(row.get("depth"), Some(&Json::from(classes)));
        assert_eq!(row.get("generated"), Some(&Json::from(16 + classes)));
    }
    let mutant = format!("{cfg}CONSTRAINT Spare\nINVARIANT Spare\n");
    let (status, row) = folder.exact(MARKS, &mutant, Strategy::Symbolic)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(ending(&row), "Spare");
    assert_eq!(row.get("depth"), Some(&Json::from(4_u64)));
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    Ok(())
}

/// None of these checks declares a layout. A reached error during the
/// inferred search takes precedence over the missing type invariant.
#[test]
fn inferred_search_preserves_the_reached_layer_for_replay() -> Checked {
    use crate::symbolic_golden::reached_error_matches_tlc;
    for name in ["NestedFcnState", "SeqStateIndex", "RecordOfFcnState"] {
        reached_error_matches_tlc("function-state-invariant-errors", name)?;
    }
    reached_error_matches_tlc("comparison-receiver-primary", "NextDivZero")
}
