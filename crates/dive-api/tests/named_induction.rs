//! Named induction and source obligations through the public API:
//! `scripts/symbolic/test_named_induction.py`'s scenarios, every refusal
//! `check_named_induction.py` and the BDD backend of
//! `source_obligations.py` word on purpose, and the example's command line.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

#[allow(dead_code, reason = "the example's `main` is not called here")]
#[path = "../examples/named_induction.rs"]
mod example;

use example::Refusal;

use std::ffi::OsString;
use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, Json, NamedInduction, ObligationRequest, ProofKey, Revision, Row, Status,
};

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn scratch(name: &str) -> Directory {
    let folder = std::env::temp_dir().join(format!(
        "dive-named-induction-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).expect("a scratch directory");
    Directory(folder)
}

const BOUNDS: &str = r"---- MODULE Bounds ----
EXTENDS Naturals
VARIABLES x,y
Init == /\ x \in {0,1} /\ y=2
Next == UNCHANGED <<x,y>>
Admit == x=0
Safety == x=x
Layout == /\ x \in {0,1} /\ y \in {2}
All == y=2
Subset == x=0
====
";

const BOUNDS_CFG: &str =
    "INIT Init\nNEXT Next\nCONSTRAINT Admit\nINVARIANT Safety\nCHECK_DEADLOCK FALSE\n";

/// A model with two actions, a tuple, a constant function and properties of
/// several strengths.
const STEPS: &str = r#"---- MODULE Steps ----
EXTENDS Integers
VARIABLES n, t
F == [i \in {1, 2} |-> i]
Init == n = 0 /\ t = <<0, 1>>
Up == n < 2 /\ n' = n + 1 /\ t' = t
Swap == t' = <<t[2], t[1]>> /\ n' = n
Next == Up \/ Swap
Layout == n \in 0..2 /\ t \in {<<0, 1>>, <<1, 0>>}
Narrow == n \in 0..1 /\ t \in {<<0, 1>>, <<1, 0>>}
Safety == n <= 2
Low == n <= 1
Never == n = 5
All == n \in 0..2
Two == n \in 0..1
Zero == n = 0
One == n = 1
Far == t[3] = 0
BadKey == t["a"] = 0
Out == F[3] = 1
Mixed ==
    /\ n \in 0..2
    /\ t[1] + t[2] = 1
    /\ F[2] = 2
====
"#;

const STEPS_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Safety Low Never\nCHECK_DEADLOCK FALSE\n";

const COUNT: &str = r"---- MODULE Count ----
EXTENDS Integers
VARIABLES n, c
Init == n = 0 /\ c = 0
Next == n' = n /\ c' = c + 1
Layout == n \in 0..1
Safety == n <= 1
All == n \in 0..1
====
";

const COUNT_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Safety\nCHECK_DEADLOCK FALSE\n";

fn write(folder: &Path, name: &str, text: &str) -> PathBuf {
    let path = folder.join(name);
    std::fs::write(&path, text).expect("a written file");
    path
}

fn request(
    module: &Path,
    config: &Path,
    layout: &str,
    candidate: &str,
    property: &str,
) -> ObligationRequest {
    let mut request = ObligationRequest::new(Revision::new(module, config));
    request.layout = Some(layout.to_owned());
    request.candidate = Some(candidate.to_owned());
    request.property = Some(property.to_owned());
    request.proof_key = ProofKey::None;
    request
}

fn run(run: &NamedInduction) -> (Status, Row) {
    symbolic::named_induction(run)
}

fn reason(row: &Row) -> String {
    row.get("reason")
        .and_then(Json::as_str)
        .expect("an inconclusive reason")
        .to_owned()
}

/// The reason of the inconclusive proof of `candidate` for `property` on
/// Steps with `layout`.
fn steps(folder: &Path, layout: &str, candidate: &str, property: &str) -> String {
    let module = write(folder, "Steps.tla", STEPS);
    let config = write(folder, "Steps.cfg", STEPS_CFG);
    let (status, row) = run(&NamedInduction::new(request(
        &module, &config, layout, candidate, property,
    )));
    assert_eq!(status, Status::Unsupported, "{candidate}: {row:?}");
    assert_eq!(
        row.get("result").and_then(Json::as_str),
        Some("inconclusive")
    );
    reason(&row)
}

#[test]
fn every_obligation_is_named_with_a_picked_state() {
    let folder = scratch("obligations");
    for (layout, candidate, property, obligation) in [
        ("Layout", "All", "Never", "initial safety"),
        ("Layout", "One", "Safety", "initiation"),
        ("Layout", "All", "Low", "safety implication"),
        ("Narrow", "Two", "Low", "complete finite destination layout"),
        ("Layout", "Two", "Low", "Up destination safety"),
        ("Layout", "Zero", "Safety", "Up preservation clause 1"),
    ] {
        let reason = steps(&folder.0, layout, candidate, property);
        let expected = format!("undischarged {obligation}; symbolic source valuation {{");
        assert!(reason.starts_with(&expected), "{candidate}: {reason}");
    }
}

#[test]
fn candidate_evaluation_refusals_keep_python_text() {
    let folder = scratch("evaluation");
    for (candidate, expected) in [
        ("Far", "tuple index outside finite domain"),
        (
            "BadKey",
            "expected a finite function or integer-indexed tuple",
        ),
        ("Out", "index outside finite function domain"),
    ] {
        assert_eq!(steps(&folder.0, "Layout", candidate, "Safety"), expected);
    }
    let module = write(&folder.0, "Count.tla", COUNT);
    let config = write(&folder.0, "Count.cfg", COUNT_CFG);
    let (_, row) = run(&NamedInduction::new(request(
        &module, &config, "Layout", "All", "Safety",
    )));
    assert_eq!(
        reason(&row),
        "the layout must cover every original variable"
    );
}

#[test]
fn a_proof_reports_every_action_root_and_clause() {
    let folder = scratch("roots");
    let module = write(&folder.0, "Steps.tla", STEPS);
    let config = write(&folder.0, "Steps.cfg", STEPS_CFG);
    let (status, row) = run(&NamedInduction::new(request(
        &module, &config, "Layout", "Mixed", "Safety",
    )));
    assert_eq!(status, Status::Success, "{row:?}");
    let line = row.dumps().expect("a line");
    assert!(line.starts_with(r#"{"result": "proved", "format": "source-named-induction-v1", "property": "Safety", "candidate": "Mixed", "layout": "Layout", "input_sha256": "#), "{line}");
    assert_eq!(row.get("clauses"), Some(&Json::from(3_u64)));
    let actions = row.get("actions").expect("actions");
    let Json::Array(actions) = actions else {
        panic!("actions is a list: {actions:?}")
    };
    let names: Vec<_> = actions
        .iter()
        .map(|action| action.get("action").and_then(Json::as_str))
        .collect();
    assert_eq!(names, [Some("Up"), Some("Swap")]);
    let reuse = row.get("reuse").expect("reuse");
    assert_eq!(reuse.get("input"), Some(&Json::from("disabled")));
    assert_eq!(reuse.get("retained"), Some(&Json::from(0_u64)));
}

/// `test_named_induction.py`: full initiation, a relocated input, a
/// mistyped certificate and changed CFG bytes.
#[test]
fn the_python_scenarios_hold() {
    let folder = scratch("scenarios");
    let one = folder.0.join("one");
    let two = folder.0.join("two");
    for side in [&one, &two] {
        std::fs::create_dir_all(side).expect("a directory");
        write(side, "Bounds.tla", BOUNDS);
        write(side, "Bounds.cfg", BOUNDS_CFG);
    }
    let bounds = |side: &Path, candidate: &str| {
        request(
            &side.join("Bounds.tla"),
            &side.join("Bounds.cfg"),
            "Layout",
            candidate,
            "Safety",
        )
    };

    let (status, failure) = run(&NamedInduction::new(bounds(&one, "Subset")));
    assert_eq!(status, Status::Unsupported);
    assert!(
        reason(&failure).contains("undischarged initiation"),
        "{failure:?}"
    );

    let receipt = folder.0.join("receipt.json");
    let mut save = NamedInduction::new(bounds(&one, "All"));
    save.save = Some(receipt.clone());
    let (status, genuine) = run(&save);
    assert_eq!(status, Status::Success, "{genuine:?}");

    let mut verify = NamedInduction::new(bounds(&two, "All"));
    verify.verify = Some(receipt.clone());
    let (status, moved) = run(&verify);
    assert_eq!(status, Status::Success, "{moved:?}");
    assert_eq!(
        moved.dumps().ok(),
        genuine.dumps().ok(),
        "identical input moved to another directory"
    );

    let text = std::fs::read_to_string(&receipt).expect("the saved certificate");
    assert!(
        text.ends_with("}\n") && text.contains(r#""clauses": 1,"#),
        "{text}"
    );
    let mistyped = write(
        &folder.0,
        "boolean.json",
        &text.replace(r#""clauses": 1,"#, r#""clauses": true,"#),
    );
    verify.verify = Some(mistyped);
    let (status, row) = run(&verify);
    assert_eq!(status, Status::Unsupported);
    assert_eq!(
        reason(&row),
        "certificate differs from independently checked obligations"
    );

    write(&two, "Bounds.cfg", &format!("{BOUNDS_CFG}\n"));
    verify.verify = Some(receipt.clone());
    let (_, row) = run(&verify);
    assert_eq!(
        reason(&row),
        "certificate belongs to a different source or configuration"
    );

    let marked = write(&folder.0, "bom.json", &format!("\u{feff}{text}"));
    verify.verify = Some(marked);
    let (_, row) = run(&verify);
    assert_eq!(
        reason(&row),
        "Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)"
    );

    let oversize = write(&folder.0, "oversize.json", &" ".repeat((1 << 20) + 1));
    verify.verify = Some(oversize);
    let (_, row) = run(&verify);
    assert_eq!(reason(&row), "oversize named induction certificate");

    let missing = folder.0.join("missing.json");
    verify.verify = Some(missing.clone());
    let (_, row) = run(&verify);
    assert_eq!(
        reason(&row),
        format!(
            "[Errno 2] No such file or directory: '{}'",
            missing.display()
        )
    );
}

#[test]
fn the_cache_retains_both_obligations_of_a_second_proof() {
    let folder = scratch("cache");
    let module = write(&folder.0, "Bounds.tla", BOUNDS);
    let config = write(&folder.0, "Bounds.cfg", BOUNDS_CFG);
    let mut cached = request(&module, &config, "Layout", "All", "Safety");
    cached.proof_key = ProofKey::Bytes([7; 32]);
    cached.obligation_cache = Some(folder.0.join("cache.json"));
    let reuse = |row: &Row, name: &str| {
        row.get("reuse")
            .and_then(|reuse| reuse.get(name))
            .cloned()
            .expect("a reuse count")
    };
    let (status, first) = run(&NamedInduction::new(cached.clone()));
    assert_eq!(status, Status::Success, "{first:?}");
    assert_eq!(reuse(&first, "input"), Json::from("new"));
    assert_eq!(reuse(&first, "discharged"), Json::from(2_u64));
    let (_, second) = run(&NamedInduction::new(cached.clone()));
    assert_eq!(reuse(&second, "input"), Json::from("authenticated"));
    assert_eq!(reuse(&second, "retained"), Json::from(2_u64));

    // Another key cannot read the file; the proof still stands.
    cached.proof_key = ProofKey::Bytes([8; 32]);
    let (status, other) = run(&NamedInduction::new(cached));
    assert_eq!(status, Status::Success);
    assert_eq!(reuse(&other, "input"), Json::from("unauthenticated"));
    assert_eq!(reuse(&other, "retained"), Json::from(0_u64));
}

#[test]
fn source_obligations_report_the_proof_and_its_refusals() {
    let folder = scratch("source");
    let module = write(&folder.0, "Bounds.tla", BOUNDS);
    let config = write(&folder.0, "Bounds.cfg", BOUNDS_CFG);
    let row = symbolic::source_obligations(&request(&module, &config, "Layout", "All", "Safety"));
    let line = row.dumps().expect("a row");
    assert!(
        line.starts_with(
            r#"{"format": "dive-source-obligations-v1", "backend": "bdd", "module_sha256": ""#
        ),
        "{line}"
    );
    assert_eq!(row.get("result"), Some(&Json::from("proved")));
    assert_eq!(row.get("retained"), Some(&Json::from(0_u64)));
    let proof = row.get("proof").expect("the proof");
    assert_eq!(proof.get("result"), Some(&Json::from("proved")));
    assert!(proof.get("reuse").is_none() && proof.get("config_sha256").is_some());

    let failed =
        symbolic::source_obligations(&request(&module, &config, "Layout", "Subset", "Safety"));
    assert_eq!(failed.get("result"), Some(&Json::from("inconclusive")));
    assert_eq!(failed.get("retained"), Some(&Json::from(0_u64)));
    assert!(reason(&failed).starts_with("undischarged initiation"));

    let mut aliased = request(&module, &config, "Layout", "All", "Safety");
    for cache in [config.clone(), folder.0.join("missing/../Bounds.cfg")] {
        aliased.obligation_cache = Some(cache);
        assert_eq!(
            reason(&symbolic::source_obligations(&aliased)),
            "source obligation receipt aliases an input"
        );
    }

    let mut unnamed = request(&module, &config, "Layout", "All", "Safety");
    unnamed.candidate = None;
    assert_eq!(
        reason(&symbolic::source_obligations(&unnamed)),
        "BDD induction requires a layout, candidate and property"
    );

    let refused = write(
        &folder.0,
        "Refused.cfg",
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT Safety\n",
    );
    let row = symbolic::source_obligations(&request(&module, &refused, "Layout", "All", "Safety"));
    assert!(reason(&row).starts_with("Dive frontend: "), "{row:?}");
}

#[test]
fn the_example_takes_the_python_command_line() {
    let words = |line: &str| {
        line.split_whitespace()
            .map(OsString::from)
            .collect::<Vec<_>>()
    };
    let run = example::parse(&words(
        "M.tla M.cfg --exporter x --layout L --candidate C --property P --save s.json --rebind",
    ))
    .expect("a command line");
    assert_eq!(run.save.as_deref(), Some(Path::new("s.json")));
    assert!(run.rebind && run.verify.is_none());
    assert_eq!(run.request.candidate.as_deref(), Some("C"));
    for (line, message) in [
        (
            "M.tla M.cfg --exporter x --layout L --candidate C --property P --save a --verify b",
            "argument --verify: not allowed with argument --save",
        ),
        (
            "M.tla --layout L",
            "the following arguments are required: config, --exporter, --candidate, --property",
        ),
        (
            "M.tla M.cfg --exporter x --layout L --candidate C --property P --bogus",
            "unrecognized arguments: --bogus",
        ),
    ] {
        assert_eq!(
            example::parse(&words(line)).err(),
            Some(Refusal::Usage(message.to_owned()))
        );
    }
}

#[cfg(unix)]
#[test]
fn the_example_takes_paths_and_refuses_names_that_are_not_utf8() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt as _;
    let line = |candidate: &[u8], cache: &[u8]| {
        let mut words: Vec<OsString> = "M.tla M.cfg --exporter x --layout L --property P"
            .split_whitespace()
            .map(OsString::from)
            .collect();
        words.push(OsString::from("--candidate"));
        words.push(OsStr::from_bytes(candidate).to_owned());
        let mut inline = b"--obligation-cache=".to_vec();
        inline.extend_from_slice(cache);
        words.push(OsStr::from_bytes(&inline).to_owned());
        words
    };
    let run = example::parse(&line(b"C", b"c\xff.json")).expect("a command line");
    assert_eq!(
        run.request.obligation_cache.as_deref(),
        Some(Path::new(OsStr::from_bytes(b"c\xff.json")))
    );
    assert_eq!(
        example::parse(&line(b"C\xff", b"c.json")).err(),
        Some(Refusal::Name("--candidate is not UTF-8".to_owned()))
    );
}

/// `D` can fail only on values no state takes. TLC reads it where `Next` and
/// the conjuncts before it lead, so the proof holds.
#[test]
fn a_partial_operator_outside_the_candidate_does_not_refuse_the_proof() {
    let folder = scratch("outside");
    let config = write(
        &folder.0,
        "Outside.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n",
    );
    for (next, candidate) in [
        ("D /\\ x < 1 /\\ x' = x + 1", "IndInv"),
        ("x < 1 /\\ D /\\ x' = x + 1", "IndInv"),
        ("\\E i \\in {1} : D /\\ x < 1 /\\ x' = x + i", "IndInv"),
        ("(D /\\ x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 0)", "IndInv"),
        ("D /\\ x < 1 /\\ x' = x + 1", "WithD"),
    ] {
        let module = format!(
            "---- MODULE Outside ----\nEXTENDS Naturals\nVARIABLE x\n\
             D == (CHOOSE i \\in {{0, 1}} : i = x) # 5\nInit == x = 0\n\
             Layout == x \\in 0..3\nSafe == x <= 1\nIndInv == x \\in 0..1\n\
             WithD == x \\in 0..1 /\\ D\nNext == {next}\n====\n"
        );
        let module = write(&folder.0, "Outside.tla", &module);
        let (status, row) = run(&NamedInduction::new(request(
            &module, &config, "Layout", candidate, "Safe",
        )));
        assert_eq!(status, Status::Success, "{next}, {candidate}: {row:?}");
    }
}

/// The inductive step of this candidate is the corpus model
/// `symbolic-induction/OneOnInductionStep`, which the pinned TLC accepts
/// from its 14 initial states. `CHOOSE` fails only where no candidate state is.
#[test]
fn a_candidate_that_excludes_the_failing_choice_is_proved() {
    let folder = scratch("one-on");
    let module = write(
        &folder.0,
        "OneOnInductionStep.tla",
        include_str!(
            "../../../conformance/corpus/symbolic-induction/specifications/OneOnInductionStep/OneOnInductionStep.tla"
        ),
    );
    let config = write(
        &folder.0,
        "M.cfg",
        "INIT Init\nNEXT Next\nINVARIANT OneOn\nCHECK_DEADLOCK FALSE\n",
    );
    let (status, row) = run(&NamedInduction::new(request(
        &module,
        &config,
        "TypeInvariant",
        "OneOn",
        "OneOn",
    )));
    assert_eq!(status, Status::Success, "{row:?}");
}

/// An index that depends on the state selects among a function's values, a
/// tuple's components and a sequence's elements. TLC accepts each step, and
/// finds the failing one where an index leaves the domain.
#[test]
fn a_state_dependent_index_is_applied() {
    let folder = scratch("state-index");
    let config = write(
        &folder.0,
        "Index.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n",
    );
    let check = |definitions: &str| {
        let module = write(
            &folder.0,
            "Index.tla",
            &format!(
                "---- MODULE Index ----\nEXTENDS Naturals, Sequences\nVARIABLE x\n{definitions}\n\
                 Init == x = 0\nLayout == x \\in 0..3\nSafe == x <= 2\n\
                 IndInv == x \\in 0..2 /\\ D\nNext == x < 2 /\\ D /\\ x' = x + 1\n====\n"
            ),
        );
        run(&NamedInduction::new(request(
            &module, &config, "Layout", "IndInv", "Safe",
        )))
    };
    for definitions in [
        "t == [i \\in 0..3 |-> 0]\nD == t[x] = 0",
        "t == <<0, 0, 0>>\nD == t[x + 1] = 0",
        "t == Append(<<0, 0>>, 0)\nD == t[x + 1] = 0",
    ] {
        let (status, row) = check(definitions);
        assert_eq!(status, Status::Success, "{definitions}: {row:?}");
    }
    for definitions in [
        "t == [i \\in 0..1 |-> 0]\nD == t[x] = 0",
        "t == <<0, 0>>\nD == t[x + 1] = 0",
    ] {
        let (status, row) = check(definitions);
        assert_eq!(status, Status::Unsupported, "{definitions}: {row:?}");
    }
}

/// `Next` reads `D` below its bound, where both disjuncts are safe to
/// explore; the candidate reads it above, where the first one short-circuits.
#[test]
fn a_bound_around_next_keeps_a_guard_from_the_states_it_does_not_read() {
    let folder = scratch("bounded-guard");
    let config = write(
        &folder.0,
        "Bounded.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n",
    );
    let module = write(
        &folder.0,
        "Bounded.tla",
        "---- MODULE Bounded ----\nEXTENDS Naturals\nVARIABLE x\n\
         D == x > 1 \\/ (CHOOSE i \\in {0, 1} : i = x) = x\n\
         Init == x = 0\nLayout == x \\in 0..3\nSafe == x <= 2\n\
         IndInv == x \\in 0..2 /\\ D\nNext == x < 2 /\\ D /\\ x' = x + 1\n====\n",
    );
    let (status, row) = run(&NamedInduction::new(request(
        &module, &config, "Layout", "IndInv", "Safe",
    )));
    assert_eq!(status, Status::Success, "{row:?}");
}
