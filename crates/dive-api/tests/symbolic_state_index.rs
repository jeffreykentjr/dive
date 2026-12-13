//! Symbolic paths through `f[x]` whose index `x` depends on the state, as
//! in `APMissionariesAndCannibals`'s `who_is_on_bank[bank_of_boat]`: every
//! answer is Core's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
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

/// Two `EXCEPT` clauses at state-dependent indices that are sometimes
/// equal: the second clause reads the first one's result through `@`.
const CLAUSES: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES i, j, f
TypeInvariant == i \in 0..2 /\ j \in 0..2 /\ f \in [0..2 -> 0..2]
Init == i = 0 /\ j = 1 /\ f = [k \in 0..2 |-> 0]
Next == /\ i' = (i + 1) % 3
        /\ j' = (j + i) % 3
        /\ f' = [f EXCEPT ![i] = 1, ![j] = (@ + 1) % 3]
Small == \A k \in 0..2 : f[k] \in 0..2
NoTwo == \A k \in 0..2 : f[k] # 2
Sequenced == ~(f[0] = 1 /\ f[2] = 1)
====
";

/// A ring buffer stepped by a state-dependent cursor, through `.fld[i]`
/// on a record of functions and `![i].fld` on a function of records.
const RING_BUFFER: &str = r#"---- MODULE Model ----
EXTENDS Naturals
VARIABLES at, buf, cells
TypeInvariant == /\ at \in 0..2
                 /\ buf \in [slots : [0..2 -> 0..3], owners : [0..2 -> SUBSET {"w"}]]
                 /\ cells \in [0..2 -> [v : 0..3, busy : BOOLEAN]]
Init == /\ at = 0
        /\ buf = [slots |-> [k \in 0..2 |-> 0], owners |-> [k \in 0..2 |-> {}]]
        /\ cells = [k \in 0..2 |-> [v |-> 0, busy |-> FALSE]]
Next == /\ at' = (at + 1) % 3
        /\ buf' = [buf EXCEPT !.slots[at] = (@ + 1) % 4, !.owners[at] = @ \cup {"w"}]
        /\ cells' = [cells EXCEPT ![at].v = (@ + 1) % 4, ![at].busy = ~@]
Agree == \A k \in 0..2 : cells[k].v = buf.slots[k] /\ (cells[k].busy = (buf.slots[k] % 2 = 1))
Low == buf.slots[0] < 2
====
"#;

/// A flag flipped at a moving index by a Boolean update of `@`, as the
/// Disruptor's `published` is.
const FLIPS: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES at, published
TypeInvariant == at \in 0..2 /\ published \in [0..2 -> BOOLEAN]
Xor(A, B) == A = ~B
Init == at = 0 /\ published = [k \in 0..2 |-> FALSE]
Next == /\ at' = (at + 1) % 3
        /\ published' = [published EXCEPT ![at] = Xor(TRUE, @)]
Ordered == published[1] => published[0]
====
";

#[test]
fn except_at_a_state_dependent_index_agrees_with_core() -> Checked {
    let folder = Folder::new("except")?;
    // `NoTwo` fails where `i = j` (after two steps) and `Low` after four;
    // `Small` and `Agree` hold on every path of five steps. `Sequenced`
    // holds only if the second clause reads the first clause's result; read
    // from the original `f`, it fails after three steps. `Ordered` fails
    // after four flips.
    for (module, invariants) in [
        (CLAUSES, "TypeInvariant Small"),
        (CLAUSES, "TypeInvariant NoTwo"),
        (CLAUSES, "TypeInvariant Sequenced"),
        (RING_BUFFER, "TypeInvariant Agree"),
        (RING_BUFFER, "TypeInvariant Low"),
        (FLIPS, "TypeInvariant"),
        (FLIPS, "TypeInvariant Ordered"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(module, &cfg, 5)?;
    }
    Ok(())
}

#[test]
fn except_at_an_index_that_can_leave_the_domain_is_refused() -> Checked {
    let folder = Folder::new("except-outside")?;
    // TLC leaves `f` unchanged at an index outside its domain, where `@` is
    // undefined; the symbolic engines refuse instead of matching it.
    let module = CLAUSES.replace("![i] = 1, ![j] = (@ + 1) % 3", "![i + 1] = 1");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nCHECK_DEADLOCK FALSE\n";
    let (status, row) = folder.check(&module, cfg, 5)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        text(&row, "reason").contains("EXCEPT index outside finite function domain"),
        "{row:?}"
    );
    Ok(())
}
