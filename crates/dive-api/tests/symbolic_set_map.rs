//! Set maps whose elements are sequences (#1851), such as
//! `q' \in {Append(q, v) : v \in 1..2}`: every answer is Core's. Each
//! element is its tuple alternatives, so equal sequences from two bindings
//! are one member and sequences of different lengths are different members;
//! one element has at most 16384 alternatives. A function on `1..n` is
//! its tuple; a Boolean element is still refused by name.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Mode, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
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
        let path = std::env::temp_dir().join(format!("dive-set-map-{name}-{}", std::process::id()));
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
        let _ = std::fs::remove_file(self.file("word.json"));
        request.trace = Some(self.file("word.json"));
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }

    /// Symbolic paths of up to `bound` steps.
    fn path(&self, bound: u32) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        self.run(CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        ))
    }

    /// The whole-model symbolic check in `mode`, with set-domain
    /// refinement when `refine`.
    fn exact(&self, mode: Mode, refine: bool) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::Symbolic,
        );
        request.mode = mode;
        request.refine_domains = refine;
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

    /// Replays the word the last check wrote, independently of it.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Default)?;
        Ok(())
    }

    /// The path of `bound` steps gives Core's answer: bounded safety where
    /// Core succeeds, Core's depth and property with a replayed word where
    /// it finds a violation.
    fn path_agrees(&self, bound: u32) -> Checked {
        let core = self.core()?;
        let (status, row) = self.path(bound)?;
        match core["verdict"].as_str() {
            Some("success") => {
                assert_eq!(status, Status::Success, "{row:?}");
                assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
            }
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{row:?}");
                let length = core["counterexample"]["trace"]["states"]
                    .as_array()
                    .ok_or("no Core word")?
                    .len();
                let depth = row
                    .get("path_depth")
                    .and_then(Json::as_int)
                    .and_then(|depth| i64::try_from(depth).ok());
                assert_eq!(depth, Some(i64::try_from(length)? - 1), "{core}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                self.replay()?;
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        }
        Ok(())
    }

    /// The exhaustive search, with and without refinement, gives Core's
    /// counts and depth.
    fn search_agrees(&self) -> Checked {
        let core = self.core()?;
        assert_eq!(core["verdict"], "success", "{core}");
        for refine in [false, true] {
            let (status, row) = self.exact(Mode::Search, refine)?;
            assert_eq!(status, Status::Success, "{refine}: {row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(
                    row.get(key),
                    Some(&number(&core, key)?),
                    "{refine} {key}: {core}"
                );
            }
        }
        Ok(())
    }

    fn path_refuses(&self, bound: u32, reason: &str) -> Checked {
        let (status, row) = self.path(bound)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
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

/// Core's statistic `key` as the engine's JSON.
fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_i64()
        .or_else(|| report[key].as_i64())
        .map(Json::from)
        .ok_or_else(|| format!("no {key}: {report}"))
}

fn text(row: &Row, key: &str) -> String {
    row.get(key)
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// The model of #1851.
const QUEUE: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE q
IsOdd(n) == n % 2 = 1
Init == q = <<>>
Next == Len(q) < 3 /\ q' \in {Append(q, v) : v \in 1..2}
Kept == Len(SelectSeq(q, IsOdd)) <= Len(q)
====
";

const KEPT: &str = "INIT Init\nNEXT Next\nINVARIANT Kept\nCHECK_DEADLOCK FALSE\n";

/// [`QUEUE`] with a declared layout for the whole-model routes.
fn typed_queue() -> String {
    QUEUE.replace(
        "Init ==",
        r"TypeInvariant == q \in {<<>>, <<1>>, <<2>>, <<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>,
    <<1, 1, 1>>, <<1, 1, 2>>, <<1, 2, 1>>, <<1, 2, 2>>,
    <<2, 1, 1>>, <<2, 1, 2>>, <<2, 2, 1>>, <<2, 2, 2>>}
Init ==",
    )
}

#[test]
fn a_successor_chosen_from_a_set_map_of_sequences_agrees_with_core() -> Checked {
    let folder = Folder::new("queue", QUEUE, KEPT)?;
    let core = folder.core()?;
    for (key, expected) in [("distinct", 15_i64), ("generated", 15), ("depth", 4)] {
        assert_eq!(number(&core, key)?, Json::from(expected), "{key}: {core}");
    }
    folder.path_agrees(3)?;
    let typed = Folder::new(
        "queue-typed",
        &typed_queue(),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Kept\nCHECK_DEADLOCK FALSE\n",
    )?;
    typed.search_agrees()?;
    let (status, row) = typed.exact(Mode::ProveInductive, false)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), "inductive-safety", "{row:?}");
    Ok(())
}

/// `v = 1` and `v = 2` give the same sequence unless `Len(q) = 2`.
const TWICE: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE q
Init == q = <<>>
Next == Len(q) < 2 /\ q' = Append(q, Len(q) + 1)
S == {IF v = 1 \/ Len(q) # 2 THEN q ELSE Tail(q) : v \in {1, 2}}
Counted == Cardinality(S) = IF Len(q) = 2 THEN 2 ELSE 1
Listed == S = IF Len(q) = 2 THEN {<<1, 2>>, <<2>>}
              ELSE IF Len(q) = 1 THEN {<<1>>} ELSE {<<>>}
Short == <<1, 2>> \notin S
====
";

#[test]
fn equal_sequences_from_two_bindings_are_one_member() -> Checked {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Counted\nINVARIANT Listed\nCHECK_DEADLOCK FALSE\n";
    Folder::new("twice", TWICE, cfg)?.path_agrees(2)?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Short\nCHECK_DEADLOCK FALSE\n";
    let violated = Folder::new("twice-violated", TWICE, cfg)?;
    assert_eq!(violated.core()?["verdict"], "invariant-violation");
    violated.path_agrees(2)
}

/// The empty sequence and longer ones are different members.
const LENGTHS: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE q
Init == q = <<>>
Next == Len(q) < 2 /\ q' = Append(q, 1)
Kept == {Tail(Append(q, v)) : v \in {1}}
Grown == {IF v = 1 THEN q ELSE Append(q, 1) : v \in {1, 2}}
Lengths == /\ (<<>> \in Kept) = (q = <<>>)
           /\ Cardinality(Grown) = 2
           /\ q \in Grown
           /\ (<<>> \in Grown) = (q = <<>>)
           /\ (<<1, 1, 1>> \in Grown) = (Len(q) = 2)
====
";

#[test]
fn sequences_of_different_lengths_are_different_members() -> Checked {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Lengths\nCHECK_DEADLOCK FALSE\n";
    Folder::new("lengths", LENGTHS, cfg)?.path_agrees(2)
}

/// A model whose `Append(q, w)` element has `first * second`
/// alternatives in its legal states: `q` is `<<v>>` for `first` values and
/// `w` holds `second`.
fn sized(first: u32, second: u32) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLES q, w
Init == q = <<0>> /\ w = 0
Next == \/ \E v \in 0..{a} : q' = <<v>> /\ w' = w
        \/ \E u \in 0..{b} : w' = u /\ q' = q
Sized == {{Append(IF Len(q) = 1 THEN q ELSE <<0>>, w) : v \in {{1}}}} # {{}}
====
",
        a = first - 1,
        b = second - 1
    )
}

#[test]
fn one_element_has_at_most_16384_alternatives() -> Checked {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Sized\n";
    // 16383 and 16384 alternatives are answered, 16385 refused.
    for (first, second) in [(127, 129), (128, 128)] {
        let name = format!("sized-{first}-{second}");
        Folder::new(&name, &sized(first, second), cfg)?.path_agrees(2)?;
    }
    let over = Folder::new("sized-over", &sized(145, 113), cfg)?;
    assert_eq!(over.core()?["verdict"], "success");
    over.path_refuses(2, "sequence operator exceeds 16384 alternatives")
}

/// A function on `1..n` as an element is its tuple, so the map is a set of
/// sequences and agrees with Core; a Boolean element is still refused.
#[test]
fn a_function_element_agrees_and_a_boolean_element_is_refused() -> Checked {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Kept\nINVARIANT Mapped\nCHECK_DEADLOCK FALSE\n";
    let module = |mapped: &str| {
        QUEUE
            .replace(r"q' \in {Append(q, v) : v \in 1..2}", r"q' = Append(q, 1)")
            .replace("Kept ==", &format!("{mapped}\nKept =="))
    };
    let function = module(r"Mapped == {[i \in {1} |-> Len(q) + v] : v \in 1..2} # {}");
    Folder::new("function", &function, cfg)?.path_agrees(3)?;
    let boolean = module(r"Mapped == {Len(q) = v : v \in 1..2} # {}");
    Folder::new("boolean", &boolean, cfg)?.path_refuses(3, "set map of compound values")
}
