//! Two action shapes of the Examples `FlashProtocol/APFlashWithMutex` on
//! symbolic paths, against Core (#1560).
//!
//! `UNCHANGED <<a, <<b, c>>>>` and `UNCHANGED <<a, pair>>` with
//! `pair == <<b, c>>` keep each of `a`, `b` and `c`, as the spec's
//! `UNCHANGED <<InvMsg, PrevData, pendVars>>` does; the model below is
//! decided by those leaves, since an action that left `c` free would
//! violate `Fine`. A field of a state variable, or of one of its function's
//! values, is one guard, as in `/\ Dir.Pending` and `/\ Proc[p].Busy`; a
//! missing field, a field of a value that is not a record, a field that is
//! not Boolean and a next-state field read before its assignment refuse by
//! name where Core stops with an evaluation error.
//! The differential ladder compares the same models with the Python engine
//! (`scripts/symbolic/differential/corpus/FIX1560u.toml`).

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// The bound a violation is looked for to: past each violation's depth.
const BOUND: u32 = 5;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    /// A folder holding `Model.tla` and a `Model.cfg` that checks
    /// `invariant` without deadlock checking.
    fn new(name: &str, module: &str, invariant: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-flash-actions-{name}-{invariant}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        let folder = Self(path);
        std::fs::write(folder.file("Model.tla"), module)?;
        std::fs::write(
            folder.file("Model.cfg"),
            format!(
                "CONSTANT K = 0\nINIT Init\nNEXT Next\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"
            ),
        )?;
        Ok(folder)
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// The symbolic path of `bound` steps, with no layout invariant.
    fn path(&self, bound: u32) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let _ = std::fs::remove_file(self.file("word.json"));
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        );
        request.trace = Some(self.file("word.json"));
        request.proof_key = ProofKey::None;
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

    /// Replays the word the path wrote, independently of it.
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

/// Checks `violated`, which Core finds violated after `depth` steps, and
/// `holds`, on which Core succeeds, by the path and by Core: the same
/// answers, depth and property. Every execution of the model ends after
/// `diameter` steps, the depth of Core's search, so the path of that bound
/// covers every state Core reaches.
fn agrees(
    name: &str,
    module: &str,
    violated: &str,
    depth: i64,
    holds: &str,
    diameter: u32,
) -> Checked {
    let folder = Folder::new(name, module, violated)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "invariant-violation", "{name}: {core}");
    assert_eq!(core["property"], violated, "{name}: {core}");
    let word = core["counterexample"]["trace"]["states"]
        .as_array()
        .ok_or("no Core word")?
        .len();
    assert_eq!(i64::try_from(word)? - 1, depth, "{name}: {core}");
    let (status, row) = folder.path(BOUND)?;
    assert_eq!(status, Status::Violation, "{name}: {row:?}");
    assert_eq!(
        row.get("path_depth")
            .and_then(Json::as_int)
            .and_then(|found| i64::try_from(found).ok()),
        Some(depth),
        "{name}: {row:?}"
    );
    let ending = row.get("ending").ok_or("no ending")?;
    assert_eq!(
        ending.get("name").and_then(Json::as_str),
        Some(violated),
        "{name}: {row:?}"
    );
    assert_eq!(
        row.get("trace_validated"),
        Some(&Json::Bool(true)),
        "{name}"
    );
    folder.replay()?;

    let folder = Folder::new(name, module, holds)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "success", "{name}: {core}");
    assert_eq!(
        core["statistics"]["depth"],
        u64::from(diameter) + 1,
        "{name}: {core}"
    );
    let (status, row) = folder.path(diameter)?;
    assert_eq!(status, Status::Success, "{name}: {row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{name}: {row:?}");
    Ok(())
}

const MODULE: &str = r"---- MODULE Model ----
EXTENDS Naturals
CONSTANT K
VARIABLES n, a, b, c
pair == <<b, c>>
rest == <<a, pair>>
Init == n = 0 /\ a = 0 /\ b = 0 /\ c = 0
Next == \/ n < 3 /\ n' = n + 1 /\ UNCHANGED rest
        \/ n < 3 /\ n' = n + 1 /\ a' = 1 - a /\ UNCHANGED <<pair>>
        \/ n < 3 /\ n' = n + 1 /\ b' = 1 /\ UNCHANGED <<a, <<c>>>>
Bad == ~(a = 1 /\ b = 1)
Fine == c = 0 /\ n <= 3
====
";

#[test]
fn nested_unchanged_agrees_with_core() -> Checked {
    agrees("nested", MODULE, "Bad", 2, "Fine", 3)
}

/// The refusal of the path on `module`.
fn refusal(name: &str, module: &str) -> Result<String, Box<dyn std::error::Error>> {
    let folder = Folder::new(name, module, "Fine")?;
    let (status, row) = folder.path(3)?;
    assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
    Ok(text(&row, "reason"))
}

/// A second `UNCHANGED` of a variable is a test that holds.
#[test]
fn repeated_unchanged_agrees_with_core() -> Checked {
    let repeated = MODULE.replace("UNCHANGED rest", "UNCHANGED <<rest, c>>");
    agrees("repeated", &repeated, "Bad", 2, "Fine", 3)
}

#[test]
fn nested_non_variables_still_refuse() -> Checked {
    let constant = MODULE.replace("UNCHANGED <<a, <<c>>>>", "UNCHANGED <<a, <<c, K>>>>");
    assert_eq!(refusal("constant", &constant)?, "UNCHANGED of non-variable");
    Ok(())
}

const FIELDS: &str = r"---- MODULE Model ----
EXTENDS Naturals
CONSTANT K
VARIABLES n, dir, proc
Init == n = 0 /\ dir = [pending |-> FALSE] /\ proc = [p \in {1, 2} |-> [busy |-> FALSE]]
Next == \/ n < 3 /\ ~dir.pending /\ dir' = [pending |-> TRUE] /\ n' = n + 1 /\ UNCHANGED proc
        \/ /\ n < 3 /\ dir.pending /\ n' = n + 1 /\ UNCHANGED dir
           /\ \E p \in {1, 2} : proc' = [proc EXCEPT ![p] = [busy |-> TRUE]]
        \/ n < 3 /\ proc[2].busy /\ dir' = [pending |-> FALSE] /\ n' = n + 1 /\ UNCHANGED proc
Bad == ~(proc[2].busy /\ ~dir.pending)
Fine == proc[1].busy => dir.pending
====
";

#[test]
fn field_guards_agree_with_core() -> Checked {
    agrees("fields", FIELDS, "Bad", 3, "Fine", 3)
}

#[test]
fn field_guards_outside_the_fragment_refuse_by_name() -> Checked {
    let missing = FIELDS.replace(r"n < 3 /\ dir.pending /\ n'", r"n < 3 /\ dir.absent /\ n'");
    let not_record = FIELDS.replace(r"~dir.pending /\ dir'", r"~n.pending /\ dir'");
    let not_boolean = FIELDS
        .replace(
            "dir = [pending |-> FALSE]",
            "dir = [pending |-> FALSE, count |-> 0]",
        )
        .replace(
            r"dir' = [pending |-> TRUE]",
            r"dir' = [pending |-> TRUE, count |-> 0]",
        )
        .replace(
            r"dir' = [pending |-> FALSE]",
            r"dir' = [pending |-> FALSE, count |-> 0]",
        )
        .replace(r"n < 3 /\ dir.pending /\ n'", r"n < 3 /\ dir.count /\ n'");
    let primed = FIELDS.replace(
        r"~dir.pending /\ dir' = [pending |-> TRUE]",
        r"~dir'.pending /\ dir' = [pending |-> TRUE]",
    );
    let cases = [
        ("missing", missing, "record lacks field absent"),
        (
            "not-record",
            not_record,
            "field selection outside a finite record domain",
        ),
        ("not-boolean", not_boolean, "expected a Boolean expression"),
        ("primed", primed, "primed state read before assignment: dir"),
    ];
    for (name, module, reason) in cases {
        assert_ne!(module, FIELDS, "{name}");
        // Core stops with an evaluation error on each, as TLC does.
        let core = Folder::new(name, &module, "Fine")?.core()?;
        assert_eq!(core["verdict"], "evaluation-error", "{name}: {core}");
        assert_eq!(refusal(name, &module)?, reason, "{name}");
    }
    Ok(())
}
