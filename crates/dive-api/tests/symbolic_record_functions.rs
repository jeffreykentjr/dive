//! Records whose fields are functions or sets on the symbolic route (#1694):
//! a ring-buffer record checked with Core's counts and depth, a
//! counterexample that replays and writes the record as a record, and the
//! record read as the function on its field names. The Python engine agrees
//! (`corpus/FIX1694.toml`).

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-record-functions-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// Writes `M.tla` and `M.cfg` into `dir`.
fn write(dir: &Path, invariant: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("M.tla"), RING)?;
    std::fs::write(
        dir.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT {invariant}\n"),
    )
}

fn symbolic(dir: &Path, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), strategy);
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    request.trace = Some(dir.join("word.json"));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("M.tla"),
        config: Some(dir.join("M.cfg")),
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

/// Whether `value` holds `{"record": {...}}` with a field named `name`.
fn has_record_with(value: &serde_json::Value, name: &str) -> bool {
    match value {
        serde_json::Value::Object(members) => {
            members
                .get("record")
                .and_then(|record| record.get(name))
                .is_some()
                || members.values().any(|item| has_record_with(item, name))
        }
        serde_json::Value::Array(items) => items.iter().any(|item| has_record_with(item, name)),
        _ => false,
    }
}

/// The shape of the Disruptor ring buffer: each slot holds a value and the
/// set of its readers.
const RING: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE rb
Idx == 0..1
Readers == {\"r1\", \"r2\"}
TypeOK == rb \\in [slots : [Idx -> 0..2], readers : [Idx -> SUBSET Readers]]
Init == rb = [slots |-> [i \\in Idx |-> 0], readers |-> [i \\in Idx |-> {}]]
Write(i) ==
    /\\ rb.readers[i] = {}
    /\\ rb' = [rb EXCEPT !.slots[i] = (@ + 1) % 3]
BeginRead(i, r) ==
    /\\ r \\notin rb.readers[i]
    /\\ rb' = [rb EXCEPT !.readers[i] = @ \\cup {r}]
EndRead(i, r) ==
    /\\ r \\in rb.readers[i]
    /\\ rb' = [rb EXCEPT !.readers[i] = @ \\ {r}, !.slots[i] = @]
Next ==
    \\E i \\in Idx :
        \\/ Write(i)
        \\/ \\E r \\in Readers : BeginRead(i, r) \\/ EndRead(i, r)
AsFunction ==
    rb = [f \\in {\"readers\", \"slots\"} |-> IF f = \"slots\" THEN rb.slots ELSE rb.readers]
NoRace == \\A i \\in Idx : rb.slots[i] < 2 \\/ rb.readers[i] = {}
====
";

#[test]
fn a_record_of_functions_gives_cores_counts() -> Checked {
    let dir = folder("success")?;
    write(&dir.0, "AsFunction")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

#[test]
fn a_violation_replays_and_writes_the_record() -> Checked {
    let dir = folder("violation")?;
    write(&dir.0, "NoRace")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    // The layered search reports Core's depth; the bounded path, its word.
    for (strategy, layered) in [
        (Strategy::Symbolic, true),
        (
            Strategy::symbolic_path(vec![5], None, symbolic::PathReceipt::default()),
            false,
        ),
    ] {
        let _ = std::fs::remove_file(dir.0.join("word.json"));
        let (status, row) = symbolic(&dir.0, strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(
            field(&row, "trace_validated")?,
            &Json::from(true),
            "{row:?}"
        );
        if layered {
            assert_eq!(field(&row, "depth")?, &number(&core, "depth")?, "{row:?}");
        }
        let word: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(dir.0.join("word.json"))?)?;
        assert!(has_record_with(&word, "slots"), "{word}");
        assert!(has_record_with(&word, "readers"), "{word}");
    }
    Ok(())
}

#[test]
fn a_bounded_path_infers_the_record_layout_field_by_field() -> Checked {
    let dir = folder("inferred")?;
    // No layout invariant: the path reads the layout from `Init` and grows
    // each field by what the actions assign it.
    std::fs::write(dir.0.join("M.tla"), RING.replace("TypeOK ==", "Shape =="))?;
    std::fs::write(
        dir.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT NoRace\n",
    )?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let mut request = CheckRequest::new(
        dir.0.join("M.tla"),
        dir.0.join("M.cfg"),
        Strategy::symbolic_path(vec![5], None, symbolic::PathReceipt::default()),
    );
    request.proof_key = ProofKey::None;
    request.trace = Some(dir.0.join("word.json"));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    let row = rows.pop().ok_or("no row")?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(
        field(&row, "trace_validated")?,
        &Json::from(true),
        "{row:?}"
    );
    let word: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(dir.0.join("word.json"))?)?;
    assert!(has_record_with(&word, "readers"), "{word}");
    Ok(())
}

/// A record whose fields differ in shape, under a function whose index is
/// also a field name: an escape of field `c` grows `c`, not `b`.
const UNDER_FUNCTION: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = [i \\in {\"b\"} |-> [b |-> {}, c |-> 0]]
Next == x' = [x EXCEPT ![\"b\"].c = IF @ < 2 THEN @ + 1 ELSE @]
Safe == x[\"b\"].c <= 2 /\\ x[\"b\"].b = {}
Low == x[\"b\"].c < 2
====
";

#[test]
fn a_property_proof_grows_a_record_field_under_a_function() -> Checked {
    for (property, verdict) in [("Safe", "success"), ("Low", "invariant-violation")] {
        let dir = folder(&format!("under-function-{property}"))?;
        std::fs::write(dir.0.join("M.tla"), UNDER_FUNCTION)?;
        std::fs::write(
            dir.0.join("M.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT {property}\n"),
        )?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], verdict, "{core}");
        let mut request =
            CheckRequest::new(dir.0.join("M.tla"), dir.0.join("M.cfg"), Strategy::Symbolic);
        request.mode = symbolic::Mode::PropertyProof {
            property: property.to_owned(),
        };
        request.proof_key = ProofKey::None;
        request.trace = Some(dir.0.join("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no rows: {outcome:?}").into());
        };
        let row = rows.pop().ok_or("no row")?;
        if verdict == "success" {
            assert_eq!(status, Status::Success, "{row:?}");
            assert_eq!(
                field(&row, "proof")?,
                &Json::Str("inductive-safety".to_owned()),
                "{row:?}"
            );
        } else {
            assert_eq!(status, Status::Violation, "{row:?}");
            assert_eq!(
                field(&row, "trace_validated")?,
                &Json::from(true),
                "{row:?}"
            );
            assert_eq!(field(&row, "depth")?, &number(&core, "depth")?, "{row:?}");
        }
    }
    Ok(())
}

/// A record with scalar fields compared with, and tested for membership in,
/// the function on its field names, in both directions.
const SCALAR: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE r
TypeOK == r \\in [a : {1, 2}]
Init == r = [a |-> 1]
Next == r' = [a |-> IF r.a = 1 THEN 2 ELSE 1]
AsFunction ==
    /\\ r = [x \\in {\"a\"} |-> r.a]
    /\\ [x \\in {\"a\"} |-> r.a] = r
    /\\ r \\in [{\"a\"} -> {1, 2}]
    /\\ [x \\in {\"a\"} |-> r.a] \\in [a : {1, 2}]
NotTwo == r # [x \\in {\"a\"} |-> 2]
====
";

#[test]
fn a_scalar_record_equals_the_function_on_its_fields_as_core_says() -> Checked {
    for (invariant, verdict) in [("AsFunction", "success"), ("NotTwo", "invariant-violation")] {
        let dir = folder(invariant)?;
        std::fs::write(dir.0.join("M.tla"), SCALAR)?;
        std::fs::write(
            dir.0.join("M.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT {invariant}\n"),
        )?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], verdict, "{core}");
        let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
        if verdict == "success" {
            assert_eq!(status, Status::Success, "{row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
            }
        } else {
            assert_eq!(status, Status::Violation, "{row:?}");
            assert_eq!(field(&row, "depth")?, &number(&core, "depth")?, "{row:?}");
            assert_eq!(
                field(&row, "trace_validated")?,
                &Json::from(true),
                "{row:?}"
            );
        }
    }
    Ok(())
}

fn check_assignment_violation(
    status: Status,
    row: &Row,
    name: &str,
    depth: u64,
    bounded: bool,
) -> Checked {
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(row, "verdict")?, &Json::from("invariant-violation"));
    assert_eq!(field(row, "depth")?, &Json::from(depth), "{row:?}");
    if bounded {
        assert_eq!(field(row, "path_depth")?, &Json::from(depth - 1));
    }
    assert_eq!(field(row, "ending")?.get("name"), Some(&Json::from(name)));
    assert_eq!(field(row, "trace_validated")?, &Json::from(true));
    Ok(())
}

/// A field with no state bits still has a domain. A counter supplies
/// bits for compiled search and exercises an assignment after one step.
#[test]
fn empty_function_assignments_check_every_alternative() -> Checked {
    let dir = folder("empty-function")?;
    std::fs::write(
        dir.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )?;
    for (initial, update, valid) in [
        ("<<>>", "(<<>> @@ <<>>)", true),
        ("Nil", "<<>>", true),
        ("42", "Nil", false),
        ("<<1>>", "Nil", false),
        ("Nil", "<<1>>", false),
        ("Nil", "[a |-> 1]", false),
        ("Nil", "IF tick = 1 THEN <<1>> ELSE <<>>", false),
    ] {
        for nested in [false, true] {
            let (bound, init, next) = if nested {
                (
                    "[1..2 -> [{} -> {0}]]",
                    format!(r"[j \in 1..2 |-> ({initial})]"),
                    format!("[f EXCEPT ![2] = ({update})]"),
                )
            } else {
                ("[{} -> {0}]", initial.to_owned(), update.to_owned())
            };
            let module = format!(
                r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLES f, tick
Nil == [i \in {{}} |-> 1]
Init == /\ f = {init} /\ tick = 0
Next == /\ tick < 2 /\ tick' = tick + 1 /\ f' = {next}
TypeOK == /\ f \in {bound} /\ tick \in 0..2
====
"
            );
            std::fs::write(dir.0.join("M.tla"), &module)?;
            let path = Strategy::symbolic_path(vec![5], None, symbolic::PathReceipt::default());
            for strategy in [Strategy::Symbolic, Strategy::compiled(1), path.clone()] {
                let bounded = strategy == path;
                let (status, row) = symbolic(&dir.0, strategy)?;
                if valid {
                    assert_eq!(status, Status::Success, "{module} {row:?}");
                    if !bounded {
                        for key in ["generated", "distinct", "depth"] {
                            assert_eq!(field(&row, key)?, &Json::from(3_u64), "{row:?}");
                        }
                    }
                } else if !nested && update.starts_with("IF tick") {
                    check_assignment_violation(status, &row, "TypeOK", 3, bounded)?;
                } else if initial == "<<1>>" || (!nested && update == "<<1>>") {
                    // Inference can now read the tuple's domain. TLC
                    // rejects it in the initial state or on the first step.
                    let depth = if initial == "<<1>>" { 1_u64 } else { 2 };
                    check_assignment_violation(status, &row, "TypeOK", depth, bounded)?;
                } else {
                    assert_eq!(status, Status::Unsupported, "{module} {row:?}");
                    // A step that leaves the layout counts once it is reached.
                    let reason = if initial != "Nil" {
                        "function domain mismatch"
                    } else if bounded {
                        "cannot certify inferred finite layout: enabled assignment leaves bounds for f"
                    } else {
                        "reachable source emits an assignment outside finite layout"
                    };
                    // The reason for the inferred layout can follow.
                    let found = field(&row, "reason")?.as_str().ok_or("a reason")?;
                    let declared = found
                        .split_once(" (the layout inferred from Init was refused too: ")
                        .map_or(found, |(declared, _)| declared);
                    assert_eq!(declared, reason, "{module} {row:?}");
                }
            }
        }
    }
    Ok(())
}

/// A nonempty value that no step assigns does not count against a function
/// layout with an empty domain. In each mutant a reached step assigns it.
/// Pinned TLC gives the counts, and `TypeOK` violated for both mutants.
#[test]
fn an_empty_function_layout_ignores_a_value_no_step_assigns() -> Checked {
    let dir = folder("empty-function-guarded")?;
    std::fs::write(
        dir.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )?;
    let conditional = r"---- MODULE M ----
EXTENDS Naturals
VARIABLES f, tick
Init == f = [i \in {} |-> 1] /\ tick = 0
Next == tick < 2 /\ tick' = tick + 1 /\ f' = IF tick >= 2 THEN <<1>> ELSE <<>>
TypeOK == f \in [{} -> {0}] /\ tick \in 0..2
====
";
    let copied = r"---- MODULE M ----
EXTENDS Naturals
VARIABLES f, g, tick
Init == f = [i \in {} |-> 1] /\ g \in {<<>>, <<1>>} /\ tick = 0
Next == tick < 2 /\ tick' = tick + 1 /\ g = <<>> /\ f' = g /\ UNCHANGED g
TypeOK == f \in [{} -> {0}] /\ g \in {<<>>, <<1>>} /\ tick \in 0..2
====
";
    for (source, from, to, counts, violated) in [
        (conditional, "tick >= 2", "tick >= 1", [3_u64, 3, 3], 3_u64),
        (copied, r"g = <<>> /\ f'", "f'", [4, 4, 3], 2),
    ] {
        let mutant = source.replace(from, to);
        assert_ne!(mutant, source);
        let path = Strategy::symbolic_path(vec![5], None, symbolic::PathReceipt::default());
        for strategy in [Strategy::Symbolic, Strategy::compiled(1), path.clone()] {
            std::fs::write(dir.0.join("M.tla"), source)?;
            let bounded = strategy == path;
            let (status, row) = symbolic(&dir.0, strategy.clone())?;
            assert_eq!(status, Status::Success, "{source} {row:?}");
            if !bounded {
                for (key, count) in ["generated", "distinct", "depth"].iter().zip(counts) {
                    assert_eq!(field(&row, key)?, &Json::from(count), "{source} {row:?}");
                }
            }
            std::fs::write(dir.0.join("M.tla"), &mutant)?;
            let (status, row) = symbolic(&dir.0, strategy)?;
            check_assignment_violation(status, &row, "TypeOK", violated, bounded)?;
        }
        std::fs::write(dir.0.join("M.tla"), &mutant)?;
        assert_eq!(core(&dir.0)?["verdict"], "invariant-violation", "{mutant}");
    }
    Ok(())
}

/// A tuple is the function on its positions. Preserve correlations
/// between entries when a step selects a whole tuple.
#[test]
fn tuple_assignment_requires_every_position_of_the_domain() -> Checked {
    let dir = folder("tuple-domain")?;
    std::fs::write(
        dir.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let template = r"---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLE f
Init == f = INITIAL
Next == f' = UPDATE
TypeOK == f \in [KEYS -> VALUES]
Inv == TEST
====
";
    for (keys, values, init, next, prop, violation) in [
        ("1..1", "{0}", "<<0>>", "<<0>>", "f[1] = 0", None),
        (
            "1..2",
            "0..1",
            "<<0,1>>",
            "IF f[1]=0 THEN <<1,0>> ELSE <<0,1>>",
            "f[1]+f[2]=1",
            None,
        ),
        (
            "{2,1}",
            "0..1",
            "<<0,1>>",
            "<<f[2],f[1]>>",
            "f[1] = 0",
            Some(("Inv", 2)),
        ),
        (
            "{1,3}",
            "0..1",
            "<<0,1>>",
            "<<0,1>>",
            "TRUE",
            Some(("TypeOK", 1)),
        ),
        (
            "0..1",
            "0..1",
            "<<0,1>>",
            "<<0,1>>",
            "TRUE",
            Some(("TypeOK", 1)),
        ),
        (
            "1..2",
            "0..1",
            "<<0,1>>",
            "IF f[1]=0 THEN <<1,0>> ELSE <<0,1,0>>",
            "TRUE",
            Some(("TypeOK", 3)),
        ),
    ] {
        let module = template
            .replace("INITIAL", init)
            .replace("UPDATE", next)
            .replace("KEYS", keys)
            .replace("VALUES", values)
            .replace("TEST", prop);
        std::fs::write(dir.0.join("M.tla"), &module)?;
        let path = Strategy::symbolic_path(vec![3], None, symbolic::PathReceipt::default());
        for strategy in [Strategy::Symbolic, Strategy::compiled(1), path.clone()] {
            let bounded = strategy == path;
            let (status, row) = symbolic(&dir.0, strategy)?;
            if let Some((name, depth)) = violation {
                check_assignment_violation(status, &row, name, depth, bounded)?;
                continue;
            }
            assert_eq!(status, Status::Success, "{module} {row:?}");
            if !bounded {
                let distinct = if keys == "1..1" { 1_u64 } else { 2_u64 };
                assert_eq!(field(&row, "generated")?, &Json::from(distinct + 1));
                for key in ["distinct", "depth"] {
                    assert_eq!(field(&row, key)?, &Json::from(distinct), "{row:?}");
                }
            }
        }
    }
    Ok(())
}

/// Two function cells from the current state are also tuple components
/// when their domains are exactly their positions.
#[test]
fn nested_function_cells_swap_as_tuples() -> Checked {
    let dir = folder("nested-tuples")?;
    let module = r"---- MODULE M ----
EXTENDS Integers
VARIABLE f
Init == f = <<<<0,1>>,<<1,0>>>>
Next == f' = <<f[2], f[1]>>
TypeOK == f \in [1..2 -> [1..2 -> 0..1]]
Safe == f[1][1] + f[1][2] = 1
Bad == f[1][1] = 0
====
";
    std::fs::write(dir.0.join("M.tla"), module)?;
    for (prop, expected) in [("Safe", Status::Success), ("Bad", Status::Violation)] {
        std::fs::write(
            dir.0.join("M.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {prop}\nCHECK_DEADLOCK FALSE\n"),
        )?;
        let path = Strategy::symbolic_path(vec![3], None, symbolic::PathReceipt::default());
        for strategy in [Strategy::Symbolic, Strategy::compiled(1), path.clone()] {
            let bounded = strategy == path;
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, expected, "{row:?}");
            if expected == Status::Violation {
                assert_eq!(
                    field(&row, "trace_validated")?,
                    &Json::from(true),
                    "{row:?}"
                );
            } else if !bounded {
                for (key, count) in [("generated", 3_u64), ("distinct", 2), ("depth", 2)] {
                    assert_eq!(field(&row, key)?, &Json::from(count), "{row:?}");
                }
            }
        }
    }
    Ok(())
}

/// No counter to supply extra bits. Two initial witnesses and two
/// transitions are still counted, while an invalid assignment must stop.
#[test]
fn checked_singleton_layout_keeps_witnesses_and_rejects_foreign_values() -> Checked {
    let dir = folder("only-empty-function")?;
    std::fs::write(
        dir.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    )?;
    for (initial, update, valid) in [
        ("Nil", "<<>>", true),
        ("<<1>>", "Nil", false),
        ("Nil", "[a |-> 0]", false),
    ] {
        std::fs::write(
            dir.0.join("M.tla"),
            format!(
                r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Nil == [i \in {{}} |-> 0]
TypeOK == x \in [{{}} -> {{0}}]
Init == x = {initial} \/ x = {initial}
Next == x' = {update} \/ UNCHANGED x
====
"
            ),
        )?;
        for workers in [1, 4] {
            let (status, row) = symbolic(&dir.0, Strategy::compiled(workers))?;
            if valid {
                assert_eq!(status, Status::Success, "{row:?}");
                for (key, expected) in [("generated", 4_u64), ("distinct", 1), ("depth", 1)] {
                    assert_eq!(field(&row, key)?, &Json::from(expected), "{row:?}");
                }
            } else if initial == "<<1>>" {
                check_assignment_violation(status, &row, "TypeOK", 1, false)?;
            } else {
                assert_eq!(status, Status::Unsupported, "{row:?}");
                assert_eq!(
                    field(&row, "reason")?,
                    &Json::from(
                        "reachable source emits an assignment outside finite layout (the layout \
                         inferred from Init was refused too: cannot certify inferred finite \
                         layout: enabled assignment leaves bounds for x)"
                    )
                );
            }
        }
    }
    Ok(())
}
