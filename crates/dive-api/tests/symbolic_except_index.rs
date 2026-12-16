//! `EXCEPT` with an index that depends on the state, on symbolic paths,
//! against Core (#1560).
//!
//! The Examples `FlashProtocol/APFlashWithMutex` writes
//! `[Proc EXCEPT ![Home].CacheState = "CACHE_I", ...]` with `Home` chosen in
//! `Init`. `[f EXCEPT ![k] = e]` is
//! `[x \in DOMAIN f |-> IF x = k THEN e ELSE f[x]]`, so the path updates `f`
//! at each alternative of `k` under its condition, with `@` that
//! alternative's member. The models cover a nested `![home].field` path
//! with `@`, two clauses whose indices alias in some reachable states, a
//! whole-value update, an index alternative that no reachable state takes,
//! and an index outside the domain, which leaves `f` as it is, as Core
//! gives. Each runs in both profiles. The differential ladder compares the
//! same models with the Python engine
//! (`scripts/symbolic/differential/corpus/FIX1560x.toml`).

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
            "dive-except-index-{name}-{invariant}-{compat_tlc}-{}",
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
        "nested",
        r#"VARIABLES home, proc, n
NODE == {"n1", "n2", "n3"}
Init == home \in NODE /\ proc = [i \in NODE |-> [cnt |-> 0, st |-> "I"]] /\ n = 0
Next == /\ n < 3 /\ n' = n + 1 /\ UNCHANGED home
        /\ \/ proc' = [proc EXCEPT ![home].cnt = @ + 1]
           \/ proc' = [proc EXCEPT ![home].st = "S", ![home].cnt = 0]
Bad == proc[home].cnt # 2
Fine == \A i \in NODE \ {home} : proc[i] = [cnt |-> 0, st |-> "I"]
"#,
        "Bad",
        2,
        "Fine",
        3,
    ),
    (
        "alias",
        r"VARIABLES home, f, n
Init == home \in {1, 2} /\ f = [i \in {1, 2} |-> 0] /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED home
        /\ \E src \in {1, 2} : f' = [f EXCEPT ![home] = @ + 1, ![src] = @ * 2]
Bad == ~(n = 1 /\ f[home] = 2)
Fine == f[home] >= n
",
        "Bad",
        1,
        "Fine",
        2,
    ),
    (
        "whole",
        r"VARIABLES home, f, n
Init == home \in {1, 2} /\ f = [i \in {1, 2} |-> 0] /\ n = 0
Next == /\ n < 3 /\ n' = n + 1
        /\ f' = [f EXCEPT ![home] = 1 - @]
        /\ home' \in {1, 2}
Bad == f # [i \in {1, 2} |-> 1]
Fine == \A i \in {1, 2} : f[i] \in {0, 1}
",
        "Bad",
        2,
        "Fine",
        3,
    ),
    (
        "unreached",
        r"VARIABLES home, f, n
Init == home \in {1, 2, 3} /\ home # 3 /\ f = [i \in {1, 2} |-> 0] /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED home
        /\ f' = [f EXCEPT ![home] = @ + 1]
Bad == f[home] # 2
Fine == f[home] = n
",
        "Bad",
        2,
        "Fine",
        2,
    ),
    (
        "outside",
        r"VARIABLES home, f, n
Init == home \in {1, 2, 3} /\ f = [i \in {1, 2} |-> 0] /\ n = 0
Next == /\ n < 2 /\ n' = n + 1 /\ UNCHANGED home
        /\ f' = [f EXCEPT ![home] = @ + 1]
Fine == n <= 2
Bad == ~(home = 3 /\ n = 2 /\ f = [i \in {1, 2} |-> 0])
",
        "Bad",
        2,
        "Fine",
        2,
    ),
];

fn module(body: &str) -> String {
    format!("---- MODULE Model ----\nEXTENDS Naturals\n{body}====\n")
}

#[test]
fn state_dependent_except_indices_agree_with_core() -> Checked {
    for &compat_tlc in &[false, true] {
        for &(name, body, bad, depth, fine, diameter) in MODELS {
            agrees(name, &module(body), compat_tlc, bad, depth, fine, diameter)?;
        }
    }
    Ok(())
}
