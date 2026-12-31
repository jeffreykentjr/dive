//! Structural sequences on symbolic paths, against Core (#1705).
//!
//! Without a layout invariant, a path lays out a field of sequences as a
//! length and one scalar per position. `Len`, `Head`, `Tail`, `Append`,
//! `s[i]`, `=`, `IF`, `SubSeq`, `SelectSeq` and `\o` work on the positions.
//! Every other operator turns the sequence back into its whole tuple
//! alternatives first. Each test here takes `\o`, `SubSeq`, `SelectSeq`, a set
//! holding a sequence or a record holding one, and checks it in a model
//! whose answer it decides. A violating invariant gives Core's
//! property at Core's depth with a word that replays independently, and a
//! safe one is bounded-safe where Core succeeds.
//!
//! `dive-symbolic/tests/structural_encoding.rs` proves that the encoding
//! is one to one, and the behavior records answer the same
//! models (`conformance/symbolic-behavior/corpus/FIX1705.toml`).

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
            "dive-path-sequences-{name}-{invariant}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        let folder = Self(path);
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
    let (status, row) = folder.path(BOUND.max(diameter))?;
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

#[test]
fn concatenation_agrees_with_core() -> Checked {
    let module = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<"a">>
Next == \/ Len(s) < 3 /\ s' = s \o <<"b">>
        \/ Len(s) < 3 /\ s' = <<"c">> \o s
Bad == s # <<"c", "a", "b">>
Fine == s \o <<>> = s /\ Len(<<"c">> \o s) = Len(s) + 1
====
"#;
    agrees("concat", module, "Bad", 2, "Fine", 2)
}

#[test]
fn subsequences_agree_with_core() -> Checked {
    let module = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<"a", "b", "c">>
Next == \/ Len(s) > 0 /\ s' = SubSeq(s, 2, Len(s))
        \/ Len(s) > 1 /\ s' = SubSeq(s, 1, Len(s) - 1)
Bad == s # <<"b">>
Fine == SubSeq(s, 1, Len(s)) = s
====
"#;
    agrees("subseq", module, "Bad", 2, "Fine", 3)
}

#[test]
fn selected_subsequences_agree_with_core() -> Checked {
    let module = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE s
IsX(e) == e = "x"
Init == s = <<>>
Next == Len(s) < 3 /\ (s' = Append(s, "x") \/ s' = Append(s, "y"))
Bad == SelectSeq(s, IsX) # <<"x", "x">>
Fine == Len(SelectSeq(s, IsX)) <= Len(s)
====
"#;
    agrees("selectseq", module, "Bad", 2, "Fine", 3)
}

#[test]
fn sets_of_sequences_agree_with_core() -> Checked {
    let module = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLES s, seen
Init == s = <<>> /\ seen = {}
Next == /\ Len(s) < 2
        /\ seen' = seen \cup {s}
        /\ (s' = Append(s, "a") \/ s' = Append(s, "b"))
Bad == ~(<<"a">> \in seen /\ s \in {<<"a", "b">>, <<"b">>})
Fine == s \notin seen
====
"#;
    agrees("sets", module, "Bad", 2, "Fine", 2)
}

#[test]
fn records_of_sequences_agree_with_core() -> Checked {
    let module = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLES s, r
Init == s = <<>> /\ r = [last |-> <<>>, n |-> 0]
Next == /\ Len(s) < 2
        /\ s' = Append(s, "a")
        /\ r' = [last |-> s, n |-> r.n + 1]
Bad == r # [last |-> <<"a">>, n |-> 2]
Fine == r.n = 0 \/ Len(r.last) = r.n - 1
====
"#;
    agrees("records", module, "Bad", 2, "Fine", 2)
}

#[test]
fn appended_records_keep_the_set_present_at_each_position() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE history
Init == history = <<>>
Next == Len(history) < 2 /\ history' = Append(history, [seen |-> 1..Len(history)])
Fine == Len(history) = 2 => history = <<[seen |-> {}], [seen |-> {1}]>>
Bad == Len(history) = 2 => Head(Tail(history)).seen = {2}
Fault == Head(history).seen = {}
====
";
    agrees("message-history", module, "Bad", 2, "Fine", 2)?;
    let (status, row) = Folder::new("message-first", module, "Fault")?.path(2)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), "SequencesHead of the empty sequence");
    Ok(())
}

#[test]
fn queues_of_sets_agree_with_core() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE t
Init == t = <<>>
Next == \/ Len(t) < 3 /\ t' = Append(t, 1..Len(t))
        \/ t = <<>> /\ t' = <<1..Len(t), {2}, 1..(Len(t) + 2), {}>>
        \/ Len(t) = 3 /\ t[1] = {} /\ t' = [t EXCEPT ![1] = 1..Len(t)]
Bad == t # <<{1, 2, 3}, {1}, {1, 2}>>
Fine == /\ Len(t) = 3 => t[1] \in {{}, {1, 2, 3}} /\ Tail(t) = <<{1}, {1, 2}>>
        /\ Len(t) = 4 => t = <<{}, {2}, {1, 2}, {}>>
BadFour == Len(t) = 4 => 1 \notin t[3]
====
";
    agrees("set-elements", module, "Bad", 4, "Fine", 4)?;
    agrees("set-tuple", module, "BadFour", 1, "Fine", 4)
}

/// A queue of `length` different numbers. At the last step it can be
/// `length` to the power of `length` tuples in its layout.
fn numbers(length: usize) -> String {
    let all: Vec<String> = (1..=length).map(|n| n.to_string()).collect();
    let even: Vec<String> = (1..=length / 2).map(|n| (2 * n).to_string()).collect();
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLE s
Init == s = <<1>>
Next == Len(s) < {length} /\ s' = Append(s, Len(s) + 1)
Even(x) == x % 2 = 0
Drop(q, i) == SubSeq(q, 1, i - 1) \o SubSeq(q, i + 1, Len(q))
Full == Len(s) = {length}
Filtered == Full => SelectSeq(s, Even) = <<{even}>>
NotFiltered == ~(Full /\ SelectSeq(s, Even) = <<{even}>>)
Prefix == Full => IsPrefix(<<{all}>>, s) /\ ~IsPrefix(<<1, 3>>, s)
NotPrefix == ~IsPrefix(<<{all}>>, s)
Sliced == /\ SubSeq(s, Len(s), Len(s)) = <<Len(s)>>
          /\ SubSeq(s, Len(s) + 1, 0) = <<>>
          /\ Append(SubSeq(s, 3, 1), SubSeq(s, 1, 1)) = << <<1>> >>
NotSliced == Full => SubSeq(s, 2, Len(s)) = <<1>> \o SubSeq(s, 3, Len(s))
Dropped == \A i \in 1..Len(s) : Len(Drop(s, i)) = Len(s) - 1 /\ i \notin ToSet(Drop(s, i))
NotDropped == Full => Drop(s, 2)[2] = 2
====
",
        even = even.join(", "),
        all = all.join(", "),
    )
}

/// Each claim with one that is false, over queues of up to `length` numbers.
fn numbers_agree(length: usize, claims: &[(&str, &str)]) -> Checked {
    let steps = u32::try_from(length)? - 1;
    let module = numbers(length);
    for (violated, holds) in claims {
        let name = format!("numbers-{length}");
        agrees(&name, &module, violated, steps.into(), holds, steps)?;
    }
    Ok(())
}

#[test]
fn long_queues_are_sliced_and_filtered_by_position() -> Checked {
    let sliced = [("NotPrefix", "Prefix"), ("NotSliced", "Sliced")];
    let all = [
        sliced[0],
        sliced[1],
        ("NotFiltered", "Filtered"),
        ("NotDropped", "Dropped"),
    ];
    for length in [5, 6, 7, 12] {
        numbers_agree(length, &all)?;
    }
    numbers_agree(16, &sliced)
}

#[test]
fn a_path_follows_a_queue_of_thirty_two_elements() -> Checked {
    let sliced = [("NotPrefix", "Prefix"), ("NotSliced", "Sliced")];
    numbers_agree(20, &sliced)?;
    numbers_agree(32, &sliced)?;
    // One past the longest queue a path lays out.
    let (status, row) = Folder::new("numbers-33", &numbers(33), "Sliced")?.path(32)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "inferred sequence layout exceeds 32 elements"
    );
    Ok(())
}

#[test]
fn a_filter_keeps_equal_elements_and_reads_only_those_in_the_queue() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLES s, k
vars == <<s, k>>
Init == s = <<>> /\ k = 1
Next == /\ Len(s) < 7
        /\ \E n \in 1..4 : s' = Append(s, n) /\ (Len(s) > 2 => n = s[1])
        /\ k' = (k % 3) + 1
Keep(n) == n # 1
Other(n) == n # k
Three(n) == (4 % (IF n = 3 THEN 0 ELSE n)) = 0
Bad == SelectSeq(s, Keep) # <<2, 3, 2, 2, 2, 2>>
Fine == /\ (s = <<>> => SelectSeq(s, Keep) = <<>> /\ SubSeq(s, 1, 0) = <<>>)
        /\ (s = <<2, 1, 3, 2, 2, 2, 2>> => SelectSeq(s, Keep) = <<2, 3, 2, 2, 2, 2>>)
        /\ (Len(s) > 0 => SubSeq(s, 2, Len(s)) = Tail(s))
BadOther == Len(SelectSeq(s, Other)) # 6 \/ k # 2
FineOther == \A i \in 1..Len(SelectSeq(s, Other)) : SelectSeq(s, Other)[i] # k
Fault == Len(s) = 7 => Len(SelectSeq(s, Three)) <= 7
Outside == Len(s) = 7 => SubSeq(s, 2, Len(s) + 1) # s
====
";
    agrees("equal", module, "Bad", 6, "Fine", 7)?;
    agrees("state-test", module, "BadOther", 7, "FineOther", 7)?;
    for (invariant, reason) in [
        ("Fault", "modulus must be a positive integer"),
        ("Outside", "SubSeq index outside the sequence"),
    ] {
        let folder = Folder::new("partial", module, invariant)?;
        assert_ne!(folder.core()?["verdict"], "success");
        let (status, row) = folder.path(7)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
    }
    Ok(())
}

#[test]
fn long_queues_of_records_and_sets_agree_with_core() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLES s, t
Init == s = <<>> /\ t = <<>>
Next == /\ Len(s) < 7
        /\ s' = Append(s, [n |-> Len(s) + 1, odd |-> Len(s) % 2 = 0])
        /\ t' = Append(t, 1..(Len(t) % 3))
Odd(m) == m.odd
Has(q) == 1 \in q
Bad == Len(SelectSeq(s, Odd)) # 4
Fine == /\ Len(s) = 7 => [i \in 1..4 |-> SelectSeq(s, Odd)[i].n] = <<1, 3, 5, 7>>
        /\ Len(s) > 2 => SubSeq(s, 2, 3) = <<[n |-> 2, odd |-> FALSE], [n |-> 3, odd |-> TRUE]>>
BadSet == Len(t) = 7 => SubSeq(t, 3, 5) = <<{1, 2}, {}, {1, 2}>>
FineSet == Len(t) = 7 => /\ SubSeq(t, 3, 5) = <<{1, 2}, {}, {1}>>
                         /\ SelectSeq(t, Has) = <<{1}, {1, 2}, {1}, {1, 2}>>
====
";
    agrees("record-queue", module, "Bad", 7, "Fine", 7)?;
    agrees("set-queue", module, "BadSet", 7, "FineSet", 7)
}
