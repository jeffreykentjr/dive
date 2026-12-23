//! The property-proof loop (slice R2a, with R2b's reuse folded in).
//!
//! The differential ladder compares the support, each certification and
//! each closure sweep with the Python engine (`gates/R2a.toml`), and the
//! checker rows compare the predicate routes (`rows/R2.toml`). These tests
//! pin what neither reaches: the routes that need a proof key, a predicate
//! file that cannot be read, the key order of every row, and the text of
//! every refusal of `property_proof.py`'s `certify`, `closure` and
//! `check_revisions`.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::input::{InputFormat, NamedExpr, Profile, SymbolicInput};
use dive_symbolic::probe::Silent;
use dive_symbolic::property::{closure, session};
use dive_symbolic::pyjson::Json;
use dive_symbolic::{Error, Flow, Limits, Mode, Options, Row, Session, Status, Step};

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
    let module = source
        .split_whitespace()
        .nth(2)
        .ok_or("a module without a name")?;
    let analysis = dive_sema::analyze_source(
        &format!("{module}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    Ok(Arc::new(
        dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?,
    ))
}

fn body(ir: &Ir, name: &str) -> Outcome<ExprId> {
    ir.root_def(name)
        .map(|def| ir.def(def).body)
        .ok_or_else(|| format!("no {name}"))
}

/// The document of a module without constants whose configuration is
/// `INIT Init`, `NEXT Next` and `INVARIANTS invariants`.
fn document(source: &str, invariants: &[&str]) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    let invariants = invariants
        .iter()
        .map(|name| {
            Ok(NamedExpr {
                name: (*name).to_owned(),
                expr: body(&ir, name)?,
            })
        })
        .collect::<Outcome<Vec<_>>>()?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants,
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Default,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    })
}

/// `check_property_proof.py`'s `CounterTrace`.
const COUNTER_TRACE: &str = r"---- MODULE CounterTrace ----
EXTENDS Integers
VARIABLES x, n
TypeOK == x \in {0,1,2}
Init == /\ x = 0 /\ n = 7
Next == \/ /\ x = 0 /\ x' = 1 /\ n' = n + 3
        \/ /\ x = 1 /\ x' = 2 /\ n' = 4
Safe == x # 2
WithinLayout == x \in {0,1,2}
====
";

/// A model whose property needs closure sweeps: `x` walks 0, 1, 2 and the
/// property excludes 3, which only the unreachable states with `y` lead
/// to, so the property alone is not inductive.
const WALK: &str = r"---- MODULE Walk ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in {0,1,2,3} /\ y \in BOOLEAN
Init == x = 0 /\ y = FALSE
Next == \/ /\ x = 0 /\ x' = 1 /\ UNCHANGED y
        \/ /\ x = 1 /\ x' = 2 /\ UNCHANGED y
        \/ /\ y /\ x' = 3 /\ UNCHANGED y
Safe == x # 3
====
";

/// [`WALK`] with deadlock checking off: `x = 2` enables no action, a
/// deadlock a property proof reports; the closure and predicate-file tests
/// turn it off.
fn walk() -> Outcome<SymbolicInput> {
    let mut doc = document(WALK, &["Safe"])?;
    doc.check_deadlock = false;
    Ok(doc)
}

fn options(property: &str) -> Options {
    let mut options = Options::default();
    options.mode = Mode::PropertyProof {
        property: property.to_owned(),
    };
    options.type_invariant = Some("TypeOK".to_owned());
    options
}

fn step(session: &mut Session, doc: &SymbolicInput, options: &Options) -> Outcome<Step> {
    session.step(doc, options, &mut Silent).map_err(text)
}

fn keys(row: &Row) -> Vec<&str> {
    row.iter().map(|(key, _)| key).collect()
}

fn int(row: &Row, key: &str) -> Outcome<u64> {
    match row.get(key) {
        Some(Json::Int(value)) => u64::try_from(value).map_err(|error| error.to_string()),
        other => Err(format!("{key}: {other:?}")),
    }
}

#[test]
fn a_projected_violation_is_rebuilt_with_its_counters() -> Outcome<()> {
    let doc = document(COUNTER_TRACE, &["Safe", "WithinLayout"])?;
    let mut session = Session::new(Limits::default());
    let found = step(&mut session, &doc, &options("Safe"))?;
    assert_eq!(found.flow, Flow::Stop(Status::Violation));
    assert_eq!(
        keys(&found.row),
        [
            "format",
            "module",
            "config",
            "property",
            "projected_integers",
            "support_bits",
            "support_variables",
            "closure_sweeps",
            "verdict",
            "ending",
            "depth",
            "trace_validated",
            "seconds"
        ]
    );
    assert_eq!(
        found.row.get("projected_integers"),
        Some(&Json::from(vec!["n"]))
    );
    assert_eq!(int(&found.row, "depth")?, 3);
    let finding = found.finding.ok_or("no finding")?;
    assert!(finding.first);
    let counters: Vec<Option<&Json>> = finding
        .trace
        .states
        .iter()
        .map(|state| state.get(&"n".to_owned()))
        .collect();
    let expected = [7_i64, 10, 4].map(Json::from);
    assert_eq!(counters, expected.iter().map(Some).collect::<Vec<_>>());
    assert!(session.violated());
    Ok(())
}

/// A counter that grows without bound.
const UNBOUNDED: &str = r"---- MODULE Unbounded ----
EXTENDS Integers
VARIABLES x, n
TypeOK == x \in {0,1}
Init == x = 0 /\ n = 0
Next == x' = 0 /\ n' = n + 1
Safe == x = 0
====
";

/// TLC's integers stop at 2^31 - 1, so the TLC profile refuses a counter
/// by name; the default profile's integers are unbounded and prove it.
#[test]
fn counters_are_refused_in_the_tlc_profile_and_proved_in_the_default_one() -> Outcome<()> {
    let mut doc = document(UNBOUNDED, &["Safe"])?;
    let proved = step(&mut Session::new(Limits::default()), &doc, &options("Safe"))?;
    assert_eq!(proved.flow, Flow::Continue, "{:?}", proved.row);
    assert_eq!(
        proved.row.get("proof"),
        Some(&Json::from("inductive-safety"))
    );
    doc.profile = Profile::Tlc;
    let reason = match Session::new(Limits::default()).step(&doc, &options("Safe"), &mut Silent) {
        Err(error) => text(error),
        Ok(refused) => format!("{:?} {:?}", refused.flow, refused.row.get("reason")),
    };
    assert!(
        reason.contains("projected integer counter n in the TLC profile"),
        "{reason}"
    );
    Ok(())
}

#[test]
fn an_inductive_property_is_proved_and_written_then_verified() -> Outcome<()> {
    let mut doc = document(COUNTER_TRACE, &["Safe", "WithinLayout"])?;
    // `x = 2` is reachable and enables no action, a deadlock the proof
    // reports.
    let stuck = step(
        &mut Session::new(Limits::default()),
        &doc,
        &options("WithinLayout"),
    )?;
    assert_eq!(stuck.flow, Flow::Stop(Status::Violation));
    assert_eq!(stuck.row.get("deadlock"), Some(&Json::from("reachable")));
    assert!(stuck.finding.is_some());
    // The rest is about the predicate file, so deadlock checking is off.
    doc.check_deadlock = false;
    let mut alone = document(COUNTER_TRACE, &["WithinLayout"])?;
    alone.check_deadlock = false;
    let mut writing = options("WithinLayout");
    writing.write_predicate = true;
    let proved = step(&mut Session::new(Limits::default()), &alone, &writing)?;
    assert_eq!(proved.flow, Flow::Continue);
    assert_eq!(
        keys(&proved.row),
        [
            "format",
            "module",
            "config",
            "property",
            "projected_integers",
            "support_bits",
            "support_variables",
            "closure_sweeps",
            "proof",
            "failed_obligation",
            "transition_obligations",
            "reused_obligations",
            "implied_invariants",
            "unchecked_invariants",
            "deadlock",
            "seconds"
        ]
    );
    assert_eq!(
        proved.row.get("proof"),
        Some(&Json::from("inductive-safety"))
    );
    assert_eq!(int(&proved.row, "closure_sweeps")?, 0);

    // With the failing `Safe` configured too, the proved set does not imply
    // it: the run stops unchecked, and the file is still written (#1844).
    let unchecked = step(&mut Session::new(Limits::default()), &doc, &writing)?;
    assert_eq!(unchecked.flow, Flow::Stop(Status::Unsupported));
    assert_eq!(
        unchecked.row.get("proof"),
        Some(&Json::from("inconclusive"))
    );
    assert_eq!(
        unchecked.row.get("reason"),
        Some(&Json::from(
            "invariant Safe not proved: not implied by the proved set of WithinLayout"
        ))
    );
    let predicate = unchecked.predicate.ok_or("no predicate")?;
    assert!(!String::from_utf8_lossy(&predicate).contains("closure_receipt"));

    // The file does not prove `Safe`: it holds the state that violates it.
    let mut verifying = options("Safe");
    verifying.verify_predicate = Some(predicate.clone());
    let failed = step(&mut Session::new(Limits::default()), &doc, &verifying)?;
    assert_eq!(failed.flow, Flow::Stop(Status::Unsupported));
    assert_eq!(
        keys(&failed.row),
        [
            "format",
            "module",
            "config",
            "property",
            "projected_integers",
            "support_bits",
            "support_variables",
            "proof",
            "failed_obligation",
            "closure_sweeps",
            "reused_obligations",
            "transition_obligations",
            "seconds"
        ]
    );
    assert_eq!(failed.row.get("proof"), Some(&Json::from("inconclusive")));
    assert_eq!(
        failed.row.get("failed_obligation"),
        Some(&Json::from("Safe"))
    );
    assert_eq!(failed.row.get("transition_obligations"), Some(&Json::Null));

    let mut again = options("WithinLayout");
    again.verify_predicate = Some(predicate);
    let checked = step(&mut Session::new(Limits::default()), &alone, &again)?;
    assert_eq!(checked.flow, Flow::Stop(Status::Success));
    assert_eq!(
        checked.row.get("proof"),
        Some(&Json::from("inductive-safety"))
    );
    assert_eq!(int(&checked.row, "reused_obligations")?, 0);
    Ok(())
}

#[test]
fn a_closure_takes_sweeps_and_a_receipt_authorizes_its_obligations() -> Outcome<()> {
    let doc = walk()?;
    let mut writing = options("Safe");
    writing.write_predicate = true;
    writing.proof_key = Some(vec![7; 32]);
    let proved = step(&mut Session::new(Limits::default()), &doc, &writing)?;
    assert!(int(&proved.row, "closure_sweeps")? > 0);
    let obligations = int(&proved.row, "transition_obligations")?;
    let predicate = proved.predicate.ok_or("no predicate")?;
    assert!(String::from_utf8_lossy(&predicate).contains("closure_receipt"));

    // With the key, every obligation the receipt lists is skipped.
    let mut verifying = options("Safe");
    verifying.verify_predicate = Some(predicate.clone());
    verifying.proof_key = Some(vec![7; 32]);
    let checked = step(&mut Session::new(Limits::default()), &doc, &verifying)?;
    assert_eq!(
        checked.row.get("proof"),
        Some(&Json::from("inductive-safety"))
    );
    assert_eq!(int(&checked.row, "reused_obligations")?, obligations);

    // Another key, or none, trusts nothing and discharges them all again.
    for key in [Some(vec![8; 32]), None] {
        verifying.proof_key = key;
        let checked = step(&mut Session::new(Limits::default()), &doc, &verifying)?;
        assert_eq!(
            checked.row.get("proof"),
            Some(&Json::from("inductive-safety"))
        );
        assert_eq!(int(&checked.row, "reused_obligations")?, 0);
    }

    // Verified and written again under the key, the receipt is the one the
    // file was checked with.
    let mut repair = verifying.clone();
    repair.proof_key = Some(vec![7; 32]);
    repair.write_predicate = true;
    let rewritten = step(&mut Session::new(Limits::default()), &doc, &repair)?;
    assert_eq!(int(&rewritten.row, "reused_obligations")?, obligations);
    assert_eq!(rewritten.predicate, Some(predicate));
    Ok(())
}

#[test]
fn a_predicate_that_cannot_be_read_is_refused_or_repaired() -> Outcome<()> {
    let doc = walk()?;
    let missing = "[Errno 2] No such file or directory: 'p.json'";

    let mut verifying = options("Safe");
    verifying.verify_predicate = Some(Vec::new());
    let mut session = Session::new(Limits::default());
    session
        .property_state()
        .unreadable_predicate(missing.to_owned());
    let refused = session.step(&doc, &verifying, &mut Silent);
    assert_eq!(refused.err(), Some(Error::refusal(missing)));

    // A file that is not a predicate is refused with the reader's text.
    verifying.verify_predicate = Some(b"[]".to_vec());
    let refused = Session::new(Limits::default()).step(&doc, &verifying, &mut Silent);
    assert!(
        matches!(&refused, Err(Error::Refusal(reason)) if reason.contains("predicate")),
        "{refused:?}"
    );

    // With --write-predicate either one is a failed candidate: the closure
    // proves the property and writes its own file.
    verifying.write_predicate = true;
    for unreadable in [true, false] {
        let mut session = Session::new(Limits::default());
        if unreadable {
            session
                .property_state()
                .unreadable_predicate(missing.to_owned());
        }
        let repaired = step(&mut session, &doc, &verifying)?;
        assert_eq!(
            repaired.row.get("proof"),
            Some(&Json::from("inductive-safety"))
        );
        assert!(int(&repaired.row, "closure_sweeps")? > 0);
        assert!(repaired.predicate.is_some());
    }
    Ok(())
}

#[test]
fn a_later_revision_reuses_the_previous_proof() -> Outcome<()> {
    let doc = walk()?;
    let mut session = Session::new(Limits::default());
    let first = step(&mut session, &doc, &options("Safe"))?;
    let obligations = int(&first.row, "transition_obligations")?;
    assert!(int(&first.row, "closure_sweeps")? > 0);
    assert_eq!(int(&first.row, "reused_obligations")?, 0);

    // The same relation: the kept closure is certified with every
    // obligation reused.
    let second = step(&mut session, &doc, &options("Safe"))?;
    assert_eq!(int(&second.row, "closure_sweeps")?, 0);
    assert_eq!(int(&second.row, "reused_obligations")?, obligations);

    // A new action keeps the encoding: only its effect is checked.
    let edited = WALK.replace(
        "        \\/ /\\ y /\\ x' = 3 /\\ UNCHANGED y\n",
        "        \\/ /\\ y /\\ x' = 3 /\\ UNCHANGED y\n        \\/ /\\ x = 2 /\\ x' = 0 /\\ UNCHANGED y\n",
    );
    assert_ne!(edited, WALK);
    let mut edited = document(&edited, &["Safe"])?;
    edited.check_deadlock = false;
    let third = step(&mut session, &edited, &options("Safe"))?;
    assert_eq!(int(&third.row, "closure_sweeps")?, 0);
    let reused = int(&third.row, "reused_obligations")?;
    assert!(0 < reused && reused < int(&third.row, "transition_obligations")?);
    assert_eq!(session.finish(), Status::Success);
    Ok(())
}

#[test]
fn the_refusals_have_python_s_text() {
    // Both are guards Python keeps: a projection over the property's cone
    // of influence is exact, so a closed cylinder is inductive and every
    // projected violation is reachable.
    assert_eq!(
        closure::NO_WITNESS,
        "projected violation has no reachable witness"
    );
    assert_eq!(session::FAILED_INDUCTION, "candidate failed induction: ");
}
