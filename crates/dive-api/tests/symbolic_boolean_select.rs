//! `IF` and state-dependent `EXCEPT` over a Boolean expression and a
//! Boolean read from the state, on symbolic paths, against Core (#1560).
//!
//! A state read of a `BOOLEAN` cell is a scalar over `FALSE` and `TRUE`, and
//! a Boolean expression such as `FALSE` or `~@` is a diagram: one value in two
//! forms. `IF` and the alternatives of an `EXCEPT` path lift the expression
//! into the scalar, as the Examples `FlashProtocol/APFlashWithMutex` (`Dir' =
//! IF Dir.Dirty THEN [Dir EXCEPT !.Dirty = FALSE, ...] ELSE ...`) and
//! `Disruptor/APDisruptor_MPMC` (`[published EXCEPT ![index] = Xor(TRUE,
//! @)]`) need. A Boolean and a string alternative make a scalar of either
//! kind, and comparing it with a string refuses by name, as does a set
//! against a scalar. The differential ladder compares the same models with
//! the Python engine (`scripts/symbolic/differential/corpus/FIX1560b.toml`).

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// The bound a violation is looked for to: past each violation's depth.
const BOUND: u32 = 5;

struct Folder(PathBuf, bool);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    /// A folder holding `Model.tla` and a `Model.cfg` that checks
    /// `invariant` without deadlock checking.
    fn new(name: &str, module: &str, invariant: &str, compat_tlc: bool) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-boolean-select-{name}-{invariant}-{compat_tlc}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        let folder = Self(path, compat_tlc);
        std::fs::write(folder.file("Model.tla"), module)?;
        std::fs::write(
            folder.file("Model.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"),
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
        request.compat_tlc = self.1;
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
            compat_tlc: self.1,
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
    compat_tlc: bool,
    violated: &str,
    depth: i64,
    holds: &str,
    diameter: u32,
) -> Checked {
    let folder = Folder::new(name, module, violated, compat_tlc)?;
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

    let folder = Folder::new(name, module, holds, compat_tlc)?;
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

/// Models: the invariant violated after `depth` steps, the one that holds,
/// and the step after which every execution ends.
const MODELS: &[(&str, &str, &str, i64, &str, u32)] = &[
    (
        "record",
        r"VARIABLES d, n
Init == d = [dirty |-> FALSE, valid |-> FALSE, who |-> {}] /\ n = 0
Next == /\ n < 3
        /\ n' = n + 1
        /\ d' = IF d.dirty
                THEN [d EXCEPT !.dirty = FALSE, !.valid = TRUE, !.who = @ \cup {n}]
                ELSE [d EXCEPT !.dirty = TRUE]
Bad == ~(d.valid /\ d.dirty)
Fine == d.valid => n >= 2
",
        "Bad",
        3,
        "Fine",
        3,
    ),
    (
        "variable",
        r"VARIABLES x, y, n
Init == x = FALSE /\ y \in BOOLEAN /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ y' = ~y
        /\ x' = IF n = 1 THEN TRUE ELSE y
Bad == ~x
Fine == n = 2 => x
",
        "Bad",
        1,
        "Fine",
        2,
    ),
    (
        "except",
        r"VARIABLES b, i, n
Init == b = [k \in 1..2 |-> FALSE] /\ i \in 1..2 /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ b' = [b EXCEPT ![i] = ~@]
        /\ i' \in 1..2
Bad == ~(b[1] /\ b[2])
Fine == n = 0 => ~(b[1] \/ b[2])
",
        "Bad",
        2,
        "Fine",
        2,
    ),
];

/// Models whose path refuses, with the reason, checking `Fine`.
const REFUSALS: &[(&str, &str, &str)] = &[
    (
        "union",
        r#"VARIABLES x, n
Init == x = "a" /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ x' = IF n = 1 THEN TRUE ELSE "a"
Fine == x = "a" \/ n # 2
"#,
        "incomparable finite values",
    ),
    (
        "set",
        r"VARIABLES x, n
Init == x = 3 /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ x' = IF n = 0 THEN {1} ELSE 3
Fine == n <= 2
",
        "mixed-type IF",
    ),
];

/// `body` as a module.
fn module(body: &str) -> String {
    format!("---- MODULE Model ----\nEXTENDS Naturals\n{body}====\n")
}

#[test]
fn boolean_alternatives_agree_with_core() -> Checked {
    for &compat_tlc in &[false, true] {
        for &(name, body, bad, depth, fine, diameter) in MODELS {
            agrees(name, &module(body), compat_tlc, bad, depth, fine, diameter)?;
        }
    }
    Ok(())
}

#[test]
fn other_kinds_of_alternative_refuse_by_name() -> Checked {
    for &compat_tlc in &[false, true] {
        for &(name, body, reason) in REFUSALS {
            let folder = Folder::new(name, &module(body), "Fine", compat_tlc)?;
            let (status, row) = folder.path(3)?;
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
            assert_eq!(text(&row, "reason"), reason, "{name} compat {compat_tlc}");
        }
    }
    Ok(())
}

/// Whether `TRUE` equals `"a"` is open in TLA+ (ADR 0172), and the union
/// row's `Fine` depends on it in the state where `x` is `TRUE` and `n` is 2:
/// Core stops there in both profiles, so the path must not answer either.
#[test]
fn core_stops_on_comparing_the_union_with_a_string() -> Checked {
    let &(name, body, _) = REFUSALS.first().ok_or("no union row")?;
    for &compat_tlc in &[false, true] {
        // A test of its own reads the same row in a folder named after it.
        let core = Folder::new("union-core", &module(body), "Fine", compat_tlc)?.core()?;
        assert_ne!(
            core["verdict"], "success",
            "{name} compat {compat_tlc}: {core}"
        );
        assert_ne!(
            core["verdict"], "invariant-violation",
            "{name} compat {compat_tlc}: {core}"
        );
    }
    Ok(())
}
