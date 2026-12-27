//! The `Sequences` operators in the symbolic core evaluator (#1651).
//!
//! A sequence is a tuple. `Append`, `Len`, `Head`, `SubSeq`, `\o` and
//! `SelectSeq` work on each alternative; the symbolic routes' counts agree
//! with Core's, and a violation is replayed at Core's depth. The Python
//! engine (`scripts/symbolic/engine.py`) reads sequences the same way.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn module(init: &str) -> String {
    format!(
        "---- MODULE Queue ----
EXTENDS Naturals, Sequences
VARIABLES q, h
IsTwo(v) == v = 2
Queues == {{<<>>}} \\cup {{<<a>> : a \\in {{1, 2}}}} \\cup ({{1, 2}} \\X {{1, 2}})
TypeOK == q \\in Queues /\\ h \\in {{<<1>>, <<2>>}}
Init == {init} /\\ h = <<1>>
Next == \\/ \\E a \\in {{1, 2}} : q' = (IF Len(q) < 2 THEN Append(q, a) ELSE <<a>>) /\\ h' = h
        \\/ q' = SubSeq(q, 2, Len(q)) /\\ h' = <<(Head(h) % 2) + 1>> \\o <<>>
Safe == SelectSeq(q, IsTwo) /= <<2, 2>>
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// An empty queue in `Init`, and one chosen from a set of sequences.
const INITS: &[&str] = &["q = <<>>", "q \\in {<<1>>, <<2>>}"];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-sequences-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, init: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Queue.tla"), module(init))?;
    std::fs::write(dir.join("Queue.cfg"), config)
}

fn symbolic(dir: &Path, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    symbolic_profile(dir, strategy, false)
}

fn symbolic_profile(
    dir: &Path,
    strategy: Strategy,
    compat_tlc: bool,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("Queue.tla"), dir.join("Queue.cfg"), strategy);
    request.compat_tlc = compat_tlc;
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    core_profile(dir, false)
}

fn core_profile(
    dir: &Path,
    compat_tlc: bool,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        compat_tlc,
        file: dir.join("Queue.tla"),
        config: Some(dir.join("Queue.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

#[test]
fn sequence_counts_agree_with_core() -> Checked {
    let dir = folder("success")?;
    for init in INITS {
        write(&dir.0, init, CONFIG)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{init}: {core}");
        let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{init}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(field(&row, key)?, &number(&core, key)?, "{init}: {key}");
        }
    }
    Ok(())
}

#[test]
fn sequence_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    let config = CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Safe");
    for init in INITS {
        write(&dir.0, init, &config)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "invariant-violation", "{init}: {core}");
        // The search reports the states on the trace, as TLC's depth
        // does; the path search reports its steps.
        let length = core["counterexample"]["trace"]["states"]
            .as_array()
            .ok_or_else(|| format!("no trace in {core}"))?
            .len();
        let path = Strategy::symbolic_path(vec![12], None, PathReceipt::default());
        for (strategy, key, expected) in [
            (Strategy::Symbolic, "depth", length),
            (path, "path_depth", length.saturating_sub(1)),
        ] {
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, Status::Violation, "{init}: {row:?}");
            assert_eq!(field(&row, "trace_validated")?, &Json::from(true), "{init}");
            assert_eq!(field(&row, key)?, &Json::from(expected), "{init}: {key}");
        }
    }
    Ok(())
}

/// Comparisons follow the insertion order, including which partial
/// callbacks are reached. Equal keys keep their order with a strict test.
#[test]
fn sorting_respects_comparison_guards_and_preserves_ties() -> Checked {
    let dir = folder("sort")?;
    let source = r"---- MODULE Queue ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
TypeOK == x \in 0..2
Init == x = 0
Next == x < 2 /\ x' = x+1
Less(a,b) == a < b
Sort(s,P(_,_)) == SortSeq(s,P)
Partial(i,j) == IF i=2 /\ j=0 THEN 1 \div 0 = 1 ELSE i < j
Good == /\ Sort(<<x,0,2>>, Less) = <<0,x,2>>
        /\ SortSeq(<<0,1,2>>, Partial) = <<0,1,2>>
        /\ Sort(<<[i |-> 1, id |-> x], [i |-> 1, id |-> 9]>>,
                LAMBDA a,b : a.i < b.i)[1].id=x
Bad == Sort(<<x,0,2>>,Less) = <<0,0,2>>
Live == SortSeq(<<0,3,2>>, Partial) = <<0,2,3>>
====";
    std::fs::write(dir.0.join("Queue.tla"), source)?;
    for (name, expected) in [
        ("Good", Status::Success),
        ("Bad", Status::Violation),
        ("Live", Status::Violation),
    ] {
        std::fs::write(
            dir.0.join("Queue.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {name}\nCHECK_DEADLOCK FALSE\n"),
        )?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
        ] {
            let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, expected, "{name}: {row:?}");
            if status == Status::Success && !bounded {
                for key in ["generated", "distinct", "depth"] {
                    assert_eq!(field(&row, key)?, &Json::from(3_u64), "{row:?}");
                }
            }
            if name == "Bad" {
                assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
                assert_eq!(field(&row, "depth")?, &Json::from(2_u64));
            }
            if name == "Live" {
                let reason = field(&row, "reason")?.as_str().ok_or("missing reason")?;
                assert!(reason.ends_with("division by zero"), "{row:?}");
                assert_eq!(field(&row, "verdict")?, &Json::from("evaluation-error"));
                assert_eq!(
                    field(&row, "error_class")?,
                    &Json::from("TLC_NESTED_EXPRESSION")
                );
                assert_eq!(field(&row, "tlc_exit_status")?, &Json::from(75_u64));
                assert_eq!(field(&row, "depth")?, &Json::from(1_u64));
            }
        }
    }
    Ok(())
}

fn empty_sequence(dir: &Path, invariant: &str) -> Checked {
    let source = format!(
        r"---- MODULE Queue ----
EXTENDS Naturals, Sequences
VARIABLE x
TypeOK == x \in 0..1
Init == x=0
Next == x'=1
Inv == {invariant}
===="
    );
    std::fs::write(dir.join("Queue.tla"), source)?;
    std::fs::write(dir.join("Queue.cfg"), format!("{CONFIG}INVARIANT Inv\n"))?;
    Ok(())
}

fn searches() -> [Strategy; 3] {
    [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
    ]
}

#[test]
fn the_empty_string_and_empty_tuple_denote_one_sequence() -> Checked {
    let dir = folder("empty-string")?;
    for expr in [
        r#"Append("",1) = <<1>>"#,
        r#"DOMAIN "" = {}"#,
        r#"<<>> \o "a" = "a""#,
        r#""é" \o <<>> = "é""#,
        r#"<<1>> \o "" = <<1>>"#,
        r#""" \o <<1>> = <<1>>"#,
        r"<<>> \in STRING",
        r"~(<<>> \notin STRING)",
        r#"Append(IF x=0 THEN "" ELSE <<>>,x) = <<x>>"#,
    ] {
        empty_sequence(&dir.0, expr)?;
        let report = core(&dir.0)?;
        assert_eq!(report["verdict"], "success", "{expr}: {report}");
        let tlc = core_profile(&dir.0, true)?;
        assert_eq!(tlc["tlc"]["exit_status"], 75, "{expr}: {tlc}");
        assert_eq!(tlc["tlc"]["verified"], false, "{expr}: {tlc}");
        for strategy in searches() {
            let (status, row) = symbolic(&dir.0, strategy.clone())?;
            assert_eq!(status, Status::Success, "{expr}: {row:?}");
            if !matches!(strategy, Strategy::SymbolicPath { .. }) {
                for (key, n) in [("generated", 3_u64), ("distinct", 2), ("depth", 2)] {
                    assert_eq!(field(&row, key)?, &Json::from(n), "{expr}: {row:?}");
                }
            }
            // The initial error class is unverified. The symbolic strategies
            // retain a refusal until the source replay proves the class.
            let (status, row) = symbolic_profile(&dir.0, strategy, true)?;
            assert_eq!(status, Status::Unsupported, "{expr}: {row:?}");
            assert!(row.get("reason").is_some());
        }
    }
    Ok(())
}

#[test]
fn empty_sequence_counterexamples_replay_in_the_selected_profile() -> Checked {
    let dir = folder("empty-string-replay")?;
    for expr in [
        r#"Append("",x) = <<0>>"#,
        r#"DOMAIN "" # {}"#,
        r#"<<>> \o "a" = "b""#,
        r"<<>> \notin STRING",
    ] {
        empty_sequence(&dir.0, &format!(r"x=0 \/ ({expr})"))?;
        let report = core(&dir.0)?;
        assert_eq!(report["verdict"], "invariant-violation", "{expr}: {report}");
        assert_eq!(
            core_profile(&dir.0, true)?["tlc"]["exit_status"],
            76,
            "{expr}"
        );
        for strategy in searches() {
            let (status, row) = symbolic(&dir.0, strategy.clone())?;
            assert_eq!(status, Status::Violation, "{expr}: {row:?}");
            assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
            assert_eq!(
                field(&row, "ending")?.get("name").and_then(Json::as_str),
                Some("Inv")
            );
            let (status, row) = symbolic_profile(&dir.0, strategy, true)?;
            crate::symbolic_golden::evaluation(status, &row, 76, true);
        }
    }
    Ok(())
}

#[test]
fn empty_concatenation_still_requires_a_sequence() -> Checked {
    let dir = folder("empty-concat")?;
    let valid = r#"(IF x=0 THEN "a" ELSE "é") \o "" = (IF x=0 THEN "a" ELSE "é")"#;
    for compat in [false, true] {
        empty_sequence(&dir.0, valid)?;
        assert_eq!(core_profile(&dir.0, compat)?["verdict"], "success");
        for strategy in searches() {
            let (status, row) = symbolic_profile(&dir.0, strategy, compat)?;
            assert_eq!(status, Status::Success, "{row:?}");
        }
        empty_sequence(&dir.0, r"<<>> \o 1 = 1")?;
        assert_eq!(core_profile(&dir.0, compat)?["tlc"]["exit_status"], 75);
        for strategy in searches() {
            let (status, row) = symbolic_profile(&dir.0, strategy, compat)?;
            assert_eq!(status, Status::Unsupported, "{row:?}");
        }
    }
    Ok(())
}
