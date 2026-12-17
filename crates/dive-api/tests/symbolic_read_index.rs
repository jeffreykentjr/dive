//! `t[i]`, `s[i]` and `f[i][j]` with an index that depends on the state, on
//! symbolic paths, against Core (#1560).
//!
//! The Examples `CigaretteSmokers/APCigaretteSmokers` reads a tuple at an
//! index chosen in the state. The path reads the tuple, sequence or
//! function at each live alternative of the index under its condition. The
//! models cover a tuple chosen in `Init`, a sequence that grows, a nested
//! read of a function's function and tuple members, an index alternative
//! that no reachable state takes, a read whose out-of-domain alternative a
//! conjunct guards, and an out-of-domain read in a reached state, which
//! Core stops on and the path refuses by name. Each runs in both profiles.
//! The differential ladder compares the same models with the Python engine
//! (`scripts/symbolic/differential/corpus/FIX1560r.toml`).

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
            "dive-read-index-{name}-{invariant}-{compat_tlc}-{}",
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
        "tuple",
        r"VARIABLES t, i, n
Init == t \in {<<0, 5, 7>>, <<1, 5, 9>>} /\ i \in {1, 2} /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED t
        /\ i' = IF t[i] < 5 THEN i + 1 ELSE i
Bad == ~(n = 1 /\ t[i] = 5 /\ t[1] = 1)
Fine == t[i] \in {0, 1, 5}
",
        "Bad",
        1,
        "Fine",
        2,
    ),
    (
        "sequence",
        r"VARIABLES s, i, n
Init == s = <<>> /\ i \in {1, 2} /\ n = 0
Next == /\ n < 3 /\ n' = n + 1 /\ s' = Append(s, n * i) /\ UNCHANGED i
Bad == ~(Len(s) >= i /\ s[i] = 2)
Fine == Len(s) >= i => s[i] = (i - 1) * i
",
        "Bad",
        2,
        "Fine",
        3,
    ),
    (
        "nested",
        r"VARIABLES home, k, n
F == [a \in {1, 2} |-> [b \in {1, 2} |-> a * 10 + b]]
G == [a \in {1, 2} |-> <<a, a + 1>>]
Init == home \in {1, 2} /\ k \in {1, 2} /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED home /\ k' = 3 - k
Bad == ~(n = 1 /\ F[home][k] = 21 /\ G[home][k] = 2)
Fine == F[home][k] = home * 10 + k /\ G[home][k] = home + k - 1
",
        "Bad",
        1,
        "Fine",
        2,
    ),
    (
        "unreached",
        r"VARIABLES home, t, n
Init == home \in {1, 2, 3} /\ home # 3 /\ t = <<4, 5>> /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED <<home, t>>
Bad == ~(n = 2 /\ t[home] = 5)
Fine == t[home] \in {4, 5}
",
        "Bad",
        2,
        "Fine",
        2,
    ),
    (
        "guarded",
        r"VARIABLES home, s, n
Init == home \in {1, 2, 3} /\ s = <<4, 5>> /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED <<home, s>>
Bad == ~(n = 2 /\ home <= 2 /\ s[home] = 5)
Fine == home <= 2 => s[home] \in {4, 5}
",
        "Bad",
        2,
        "Fine",
        2,
    ),
];

/// An index outside the tuple's domain in a reached state.
const OUTSIDE: &str = r"VARIABLES home, t, n
Init == home \in {1, 2, 3} /\ t = <<4, 5>> /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED <<home, t>>
Fine == t[home] > 0
";

fn module(body: &str) -> String {
    format!("---- MODULE Model ----\nEXTENDS Naturals, Sequences\n{body}====\n")
}

#[test]
fn state_dependent_read_indices_agree_with_core() -> Checked {
    for &compat_tlc in &[false, true] {
        for &(name, body, bad, depth, fine, diameter) in MODELS {
            agrees(name, &module(body), compat_tlc, bad, depth, fine, diameter)?;
        }
    }
    Ok(())
}

#[test]
fn a_reached_read_outside_the_domain_is_refused() -> Checked {
    for &compat_tlc in &[false, true] {
        let folder = Folder::new("outside", &module(OUTSIDE), "Fine", compat_tlc)?;
        let core = folder.core()?;
        assert_ne!(core["verdict"], "success", "{core}");
        let (status, row) = folder.path(2)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(
            text(&row, "reason"),
            "index outside finite function domain",
            "{row:?}"
        );
    }
    Ok(())
}
