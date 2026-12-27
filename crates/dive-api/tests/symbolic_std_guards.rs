//! Standard operators as action guards, and `SequencesExt`'s `IsPrefix`, on
//! symbolic paths, against Core (#1560).
//!
//! The Examples `tcp/APtcp` guards its actions with
//! `IsPrefix(<<"SYN">>, network[local])`. TLC calls a standard operator's
//! Java method on its argument values, so such a conjunct is one test.
//! Assignments stay on their own path: the models below assign with
//! `x' = e` and `x' \in S` at the top level and inside disjuncts next to
//! the guard. `IsPrefix` reads as its `SequencesExt` definition, and Core
//! gives the same answers for it and for that definition on every model
//! here, in both profiles. A non-sequence passed to `Contains`, a guard
//! that reads an unassigned next-state value or is not Boolean, and
//! elements of different kinds refuse by name. The differential ladder
//! compares the same models with the Python engine
//! (`scripts/symbolic/differential/corpus/FIX1560p.toml`).

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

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
        // Tests of one process run on threads and share their names.
        static FOLDERS: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "dive-std-guards-{name}-{invariant}-{compat_tlc}-{}-{}",
            std::process::id(),
            FOLDERS.fetch_add(1, Ordering::Relaxed)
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

/// The `SequencesExt` definition of `IsPrefix`, for Core to compare with.
const DEFINITION: &str =
    "Pre(p, q) == Len(p) <= Len(q) /\\ SubSeq(p, 1, Len(p)) = SubSeq(q, 1, Len(p))\n";

/// Models with `PRE` for the prefix test: the invariant violated after
/// `depth` steps, the one that holds, and the step after which every
/// execution ends.
const MODELS: &[(&str, &str, &str, i64, &str, u32)] = &[
    (
        "guard",
        r#"VARIABLES net, seen
Msgs == {"SYN", "ACK", "FIN"}
Init == net = <<>> /\ seen = 0
Next == \/ Len(net) < 3 /\ \E m \in Msgs : net' = Append(net, m) /\ UNCHANGED seen
        \/ PRE(<<"SYN">>, net) /\ seen' = 1 /\ net' = Tail(net)
        \/ PRE(<<"SYN", "ACK">>, net) /\ net' = <<>> /\ seen' = 2
        \/ PRE(<<>>, net) /\ Len(net) = 3 /\ net' = <<>> /\ seen' \in {0, seen}
Bad == seen # 2
Fine == seen \in 0..2
"#,
        "Bad",
        3,
        "Fine",
        6,
    ),
    (
        "invariant",
        r#"VARIABLE s
Init == s = <<>>
Next == Len(s) < 3 /\ \E m \in {"a", "b"} : s' = Append(s, m)
Bad == ~PRE(<<"a", "b">>, s)
Fine == /\ PRE(<<>>, s) /\ PRE(s, s)
        /\ ~PRE(s \o <<"a">>, s)
        /\ (PRE(<<"b">>, s) => ~PRE(<<"a">>, s))
"#,
        "Bad",
        2,
        "Fine",
        3,
    ),
    (
        "assign",
        r#"VARIABLES s, k
Init == s = <<>> /\ k = 0
Next == /\ k < 2
        /\ PRE(<<>>, s)
        /\ k' = k + 1
        /\ s' \in {Append(s, "a"), Append(s, "b")}
Bad == s # <<"b", "a">>
Fine == Len(s) = k
"#,
        "Bad",
        2,
        "Fine",
        2,
    ),
];

/// Models whose path refuses, with the reason, checking `Fine`.
const REFUSALS: &[(&str, &str, &str)] = &[
    (
        "mixed",
        r#"VARIABLE s
Init == s \in {<<1>>, <<"a">>, <<1, "a">>}
Next == UNCHANGED s
Fine == PRE(s, <<1, 2>>) \/ ~PRE(s, <<1, 2>>)
"#,
        "incomparable finite values",
    ),
    (
        "primed",
        r#"VARIABLE s
Init == s = <<>>
Next == PRE(<<"a">>, s') /\ s' = <<"a">>
Fine == Len(s) <= 2
"#,
        "primed state read before assignment: s",
    ),
    (
        "not-boolean",
        r"VARIABLE s
Init == s = <<>>
Next == Len(s) /\ s' = s
Fine == Len(s) <= 2
",
        "expected a Boolean expression",
    ),
];

/// `body` as a module, with `PRE` read as `IsPrefix` or as its definition.
fn module(body: &str, definition: bool) -> String {
    let (name, extra) = if definition {
        ("Pre(", DEFINITION)
    } else {
        ("IsPrefix(", "")
    };
    format!(
        "---- MODULE Model ----\nEXTENDS Naturals, Sequences, SequencesExt\n{extra}{}====\n",
        body.replace("PRE(", name)
    )
}

/// The fields of a Core report that the prefix test compares.
fn answer(report: &serde_json::Value) -> serde_json::Value {
    serde_json::json!([
        report["verdict"],
        report["property"],
        report["statistics"]["distinct"],
        report["statistics"]["generated"],
        report["statistics"]["depth"],
    ])
}

#[test]
fn core_reads_is_prefix_as_its_definition() -> Checked {
    for &compat_tlc in &[false, true] {
        for &(name, body, bad, _, fine, _) in MODELS {
            for invariant in [bad, fine] {
                let std = Folder::new(name, &module(body, false), invariant, compat_tlc)?.core()?;
                let def = Folder::new(name, &module(body, true), invariant, compat_tlc)?.core()?;
                assert_eq!(
                    answer(&std),
                    answer(&def),
                    "{name} {invariant} compat {compat_tlc}"
                );
            }
        }
    }
    Ok(())
}

/// The first and last matching positions can depend on the current
/// state. A skipped comparison can fail if the search direction changes.
#[test]
fn sequence_search_keeps_the_predicate_frame_and_order() -> Checked {
    let body = r"VARIABLE x
TypeInvariant == x \in 0..2
Init == x=0
Next == x < 2 /\ x'=x+1
Hit(i) == i=x
Find(s, P(_)) == SelectLastInSeq(s, P)
Partial(i) == 1 \div i > 0
Good == /\ Find(<<0,1,2,1>>, Hit) = (IF x=1 THEN 4 ELSE x+1)
        /\ SelectInSeq(<<0,1,2,1>>, Hit) = x+1
        /\ Find(<<>>, Partial)=0
        /\ Find(<<0,1>>, Partial)=2
        /\ SelectInSeq(<<1,0>>, Partial)=1
        /\ Find(<<x,0,x>>, LAMBDA j: j=x) = 3
        /\ SelectInSeq(<<1,2>>, LAMBDA j: j>2) = 0
Bad == Find(<<0,1,2,1>>, Hit) = x+1
Live == Find(<<1,0>>, Partial)=1
";
    for profile in [false, true] {
        let src = module(body, false);
        agrees("search", &src, profile, "Bad", 1, "Good", 2)?;
        let folder = Folder::new("search-live", &src, "Live", profile)?;
        let (status, row) = folder.path(2)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(text(&row, "verdict"), "evaluation-error");
        assert_eq!(text(&row, "error_class"), "TLC_NESTED_EXPRESSION");
        assert_eq!(row.get("tlc_exit_status"), Some(&Json::from(75_u64)));
        assert_eq!(row.get("depth"), Some(&Json::from(1_u64)));
        assert_eq!(text(&row, "reason"), "division by zero", "{row:?}");
        let folder = Folder::new("search-counts", &src, "TypeInvariant Good", profile)?;
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.compat_tlc = profile;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert_eq!(outcome, Outcome::Done(Status::Success), "{rows:?}");
            let row = rows.pop().ok_or("no row")?;
            for key in ["generated", "distinct", "depth"] {
                assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn prefix_guards_and_invariants_agree_with_core() -> Checked {
    for &compat_tlc in &[false, true] {
        for &(name, body, bad, depth, fine, diameter) in MODELS {
            agrees(
                name,
                &module(body, false),
                compat_tlc,
                bad,
                depth,
                fine,
                diameter,
            )?;
        }
    }
    Ok(())
}

#[test]
fn guards_outside_the_fragment_refuse_by_name() -> Checked {
    for &compat_tlc in &[false, true] {
        for &(name, body, reason) in REFUSALS {
            let folder = Folder::new(name, &module(body, false), "Fine", compat_tlc)?;
            let (status, row) = folder.path(3)?;
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
            assert_eq!(text(&row, "reason"), reason, "{name} compat {compat_tlc}");
        }
    }
    Ok(())
}

/// The former unsupported guard in `FIX1560p`. The reset revisits the
/// empty sequence, and two appends give the longest shortest path.
#[test]
fn contains_reads_the_current_length_and_replays_a_missing_member() -> Checked {
    let body = r#"VARIABLE s
Init == s = <<>>
Next == \/ Len(s) < 2 /\ s' = Append(s, "a")
        \/ Contains(s, "a") /\ s' = <<>>
Fine == Len(s) <= 2
Bad == ~Contains(s, "a")
"#;
    for profile in [false, true] {
        agrees(
            "contains",
            &module(body, false),
            profile,
            "Bad",
            1,
            "Fine",
            2,
        )?;
        let bad = body.replace(r#"Contains(s, "a")"#, r#"Contains(1, "a")"#);
        let folder = Folder::new("nonsequence", &module(&bad, false), "Fine", profile)?;
        let (status, row) = folder.path(3)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(
            text(&row, "reason"),
            "sequence operand for SequencesExtContains",
            "{row:?}"
        );
    }
    Ok(())
}
