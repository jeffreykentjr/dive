//! `\E s \in SUBSET S` and `{s \in SUBSET S : P}` on the symbolic routes.
//!
//! A binder over `SUBSET S`, where `S` is a finite set of scalars, walks
//! every subset of `S` as a set-valued scalar; a subset is present where all
//! its members are, so `S` may depend on the state. The verdicts, counts,
//! depths and replayed counterexamples are Core's. A powerset of more than
//! 4096 subsets, or of anything but a finite set of scalars, is refused by
//! name. The Python engine (`scripts/symbolic/engine.py`) reads them the same
//! way.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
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
        let path = std::env::temp_dir().join(format!("dive-subset-{name}-{}", std::process::id()));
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

    fn run(&self, mut request: CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut rows = Vec::new();
        request.trace = Some(self.file("word.json"));
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }

    /// The full symbolic check, in the TLC profile when `tlc`.
    fn whole(&self, tlc: bool) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::Symbolic,
        );
        request.proof_key = ProofKey::None;
        request.type_invariant = Some("TypeOK".to_owned());
        request.compat_tlc = tlc;
        self.run(request)
    }

    /// Symbolic paths of up to `bound` steps.
    fn path(&self, bound: u32) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let _ = std::fs::remove_file(self.file("word.json"));
        let request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        );
        self.run(request)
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

    /// Both symbolic checks give Core's answer: its counts where it
    /// succeeds, its depth and a replayed word where it finds a violation.
    fn agrees_with_core(&self, bound: u32) -> Checked {
        let core = self.core()?;
        let (status, row) = self.whole(false)?;
        let (path_status, path_row) = self.path(bound)?;
        match core["verdict"].as_str() {
            Some("success") => {
                assert_eq!(status, Status::Success, "{row:?}");
                for key in ["distinct", "generated", "depth"] {
                    assert_eq!(row.get(key), Some(&number(&core, key)?), "{key}: {core}");
                }
                assert_eq!(path_status, Status::Success, "{path_row:?}");
                assert_eq!(text(&path_row, "verdict"), "bounded-safe");
            }
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{row:?}");
                assert_eq!(row.get("depth"), Some(&number(&core, "depth")?), "{core}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                assert_eq!(path_status, Status::Violation, "{path_row:?}");
                let length = core["counterexample"]["trace"]["states"]
                    .as_array()
                    .ok_or("no Core word")?
                    .len();
                let depth = path_row
                    .get("path_depth")
                    .and_then(Json::as_int)
                    .and_then(|depth| i64::try_from(depth).ok());
                assert_eq!(depth, Some(i64::try_from(length)? - 1), "{core}");
                assert_eq!(path_row.get("trace_validated"), Some(&Json::Bool(true)));
                self.replay()?;
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        }
        Ok(())
    }

    /// Both symbolic checks refuse with `reason`.
    fn refuses(&self, reason: &str, tlc: bool) -> Checked {
        let (status, row) = self.whole(tlc)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
        if !tlc {
            let (status, row) = self.path(3)?;
            assert_eq!(status, Status::Unsupported, "{row:?}");
            assert_eq!(text(&row, "reason"), reason, "{row:?}");
        }
        Ok(())
    }
}

/// Core's `statistics` member `key`.
fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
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

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// A set that grows by any superset of itself, as `bcastFolklore`'s
/// `Receive` picks its messages.
const GROW: &str = r"---- MODULE Model ----
VARIABLE seen
TypeOK == seen \in SUBSET {1, 2, 3}
Init == seen = {}
Next == \E s \in SUBSET {1, 2, 3} : seen \subseteq s /\ s # seen /\ seen' = s
Full == seen # {1, 2, 3}
====
";

#[test]
fn a_subset_binder_agrees_with_core() -> Checked {
    Folder::new("grow", GROW, CFG)?.agrees_with_core(3)?;
    Folder::new("grow-violation", GROW, &format!("{CFG}INVARIANT Full\n"))?.agrees_with_core(3)
}

/// `bosco`'s shape: subsets of a product of processes and messages.
const PAIRS: &str = r#"---- MODULE Model ----
VARIABLE rcvd
TypeOK == rcvd \in SUBSET ({1, 2} \X {"a", "b"})
Init == rcvd = {}
Next == \E r \in SUBSET ({1, 2} \X {"a", "b"}) : rcvd \subseteq r /\ rcvd' = r
Apart == ~(<<1, "a">> \in rcvd /\ <<2, "b">> \in rcvd)
====
"#;

#[test]
fn subsets_of_a_product_agree_with_core() -> Checked {
    Folder::new("pairs", PAIRS, CFG)?.agrees_with_core(3)?;
    Folder::new("pairs-violation", PAIRS, &format!("{CFG}INVARIANT Apart\n"))?.agrees_with_core(3)
}

/// `MissionariesAndCannibals`' shape: the powerset of a state variable.
const BANKS: &str = r"---- MODULE Model ----
VARIABLES left, right
TypeOK == left \in SUBSET {1, 2, 3} /\ right \in SUBSET {1, 2, 3}
Init == left = {1, 2, 3} /\ right = {}
Next == \/ \E S \in SUBSET left :
             /\ S # {}
             /\ left' = left \ S
             /\ right' = right \cup S
        \/ \E S \in SUBSET right :
             /\ S # {} /\ 3 \notin S
             /\ right' = right \ S
             /\ left' = left \cup S
Crossed == left # {}
====
";

#[test]
fn the_powerset_of_a_state_variable_agrees_with_core() -> Checked {
    Folder::new("banks", BANKS, CFG)?.agrees_with_core(4)?;
    Folder::new(
        "banks-violation",
        BANKS,
        &format!("{CFG}INVARIANT Crossed\n"),
    )?
    .agrees_with_core(4)
}

/// A set builder over a powerset, filtered by the state.
const BUILDER: &str = r"---- MODULE Model ----
VARIABLE seen
TypeOK == seen \in SUBSET {1, 2, 3}
Init == seen = {1}
Next == \E s \in {t \in SUBSET {1, 2, 3} : seen \subseteq t /\ t # seen} : seen' = s
Two == 2 \notin seen
====
";

#[test]
fn a_set_builder_over_a_powerset_agrees_with_core() -> Checked {
    Folder::new("builder", BUILDER, CFG)?.agrees_with_core(2)?;
    Folder::new(
        "builder-violation",
        BUILDER,
        &format!("{CFG}INVARIANT Two\n"),
    )?
    .agrees_with_core(2)
}

/// `SUBSET {}` has one member, the empty set.
const EMPTY: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE n
TypeOK == n \in 0..2
Init == n = 0
Next == \E s \in SUBSET {} : s = {} /\ n < 2 /\ n' = n + 1
Two == n # 2
====
";

#[test]
fn the_powerset_of_the_empty_set_agrees_with_core() -> Checked {
    Folder::new("empty", EMPTY, CFG)?.agrees_with_core(2)?;
    Folder::new("empty-violation", EMPTY, &format!("{CFG}INVARIANT Two\n"))?.agrees_with_core(2)
}

/// An alphabet of 0, 1, 2 and 3 members, by the state.
const SHIFT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES k, pick
TypeOK == k \in 0..3 /\ pick \in SUBSET {1, 2, 3}
Init == k = 0 /\ pick = {}
Next == \E s \in SUBSET {i \in 1..3 : i <= k} :
          /\ pick' = s
          /\ k' = IF k = 3 THEN 0 ELSE k + 1
All == pick # {1, 2, 3}
====
";

#[test]
fn an_alphabet_that_changes_size_agrees_with_core() -> Checked {
    Folder::new("shift", SHIFT, CFG)?.agrees_with_core(5)?;
    Folder::new("shift-violation", SHIFT, &format!("{CFG}INVARIANT All\n"))?.agrees_with_core(5)
}

/// `\A` over a powerset whose body is false for one subset, `{x, 3}`, which
/// is a subset only where `x` is 1 or 2.
const FORALL: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = IF \A s \in SUBSET {1, 2, 3} : s # {x, 3} THEN x + 1 ELSE 0
Low == x < 1
====
";

#[test]
fn a_forall_false_for_one_subset_agrees_with_core() -> Checked {
    Folder::new("forall", FORALL, CFG)?.agrees_with_core(3)?;
    Folder::new("forall-violation", FORALL, &format!("{CFG}INVARIANT Low\n"))?.agrees_with_core(3)
}

/// A primed variable chosen from a filter of a powerset.
const PRIMED: &str = r"---- MODULE Model ----
VARIABLE a
TypeOK == a \in SUBSET {1, 2}
Init == a = {}
Next == a' \in {s \in SUBSET {1, 2} : 1 \in s}
Both == a # {1, 2}
====
";

#[test]
fn a_primed_choice_from_a_powerset_filter_agrees_with_core() -> Checked {
    Folder::new("primed", PRIMED, CFG)?.agrees_with_core(3)?;
    Folder::new(
        "primed-violation",
        PRIMED,
        &format!("{CFG}INVARIANT Both\n"),
    )?
    .agrees_with_core(3)
}

/// The same over a powerset and a filter that read the state.
const PRIMED_STATE: &str = r"---- MODULE Model ----
VARIABLES a, b
TypeOK == a \in SUBSET {1} /\ b \in SUBSET {1}
Init == a = {} /\ b = {}
Next == a' \in {s1 \in SUBSET (a \cup {1}) : s1 # b} /\ b' = a
Back == ~(a = {} /\ b = {1})
====
";

#[test]
fn a_primed_choice_from_a_state_powerset_filter_agrees_with_core() -> Checked {
    Folder::new("primed-state", PRIMED_STATE, CFG)?.agrees_with_core(4)?;
    Folder::new(
        "primed-state-violation",
        PRIMED_STATE,
        &format!("{CFG}INVARIANT Back\n"),
    )?
    .agrees_with_core(4)
}

/// An alphabet that gains a member each step, filtered by the state.
const GAIN: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES a, n
TypeOK == a \in SUBSET {1, 2, 3} /\ n \in 1..3
Init == a = {} /\ n = 1
Next == /\ n < 3
        /\ n' = n + 1
        /\ a' \in {s \in SUBSET (a \cup {n}) : s # a}
Pair == a # {1, 2}
====
";

#[test]
fn a_primed_choice_from_a_growing_alphabet_agrees_with_core() -> Checked {
    Folder::new("gain", GAIN, CFG)?.agrees_with_core(2)?;
    Folder::new("gain-violation", GAIN, &format!("{CFG}INVARIANT Pair\n"))?.agrees_with_core(2)
}

/// Thirteen members are 8192 subsets: refused rather than walked.
const WIDE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == \E s \in SUBSET (0..12) : 0 \in s /\ x' = 1 - x
====
";

#[test]
fn a_powerset_of_more_than_4096_subsets_is_refused() -> Checked {
    Folder::new("wide", WIDE, CFG)?.refuses("powerset binder exceeds 4096 subsets", false)
}
