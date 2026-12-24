//! The layout of a symbolic-path check without a named type invariant
//! (#1820).
//!
//! The first configured invariant that binds as a layout, one finite bound
//! for every state variable, is the layout; the others are passed over in
//! configuration order. When none binds, or a source leaves the chosen
//! layout, the layout is inferred from `Init`. Each layout after the first
//! is bound in a new manager. `bounded_path.py` chooses the same way; the
//! differential corpus `FIX1820` compares the two event by event.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::Manager;
use dive_symbolic::input::{InputFormat, NamedExpr, Profile, SymbolicInput};
use dive_symbolic::path::{self, Answer, OUTSIDE_LAYOUT, Query};
use dive_symbolic::probe::{Probe, Silent};
use dive_symbolic::pyjson::Json;

use dive_symbolic::{Error, LayoutExit, Limits, Options, Session};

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
/// `INIT Init`, `NEXT Next` and the invariants `names`, in that order.
fn document(source: &str, names: &[&str]) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    let invariants = names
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
        check_deadlock: false,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants,
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: Profile::Default,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    })
}

/// The binds, new managers and refusals of a check, in order. A refusal is
/// kept once, however many binders pass it on.
#[derive(Default)]
struct Steps(Vec<String>);

impl Probe for Steps {
    fn begin(&mut self, kind: &'static str) {
        self.0.push(format!("begin {kind}"));
    }

    fn failed(&mut self, error: &Error) {
        let step = format!("failed {error}");
        if self.0.last() != Some(&step) {
            self.0.push(step);
        }
    }

    fn trial(&mut self, _escapes: &Json) {
        self.0.push("trial".to_owned());
    }

    fn fresh(&mut self) {
        self.0.push("fresh".to_owned());
    }
}

fn check(
    source: &str,
    names: &[&str],
    type_invariant: Option<&str>,
    bound: u32,
    probe: &mut dyn Probe,
) -> Outcome<Result<Answer, Error>> {
    let input = document(source, names)?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let query = Query {
        type_invariant,
        bounds: &[bound],
        k_induction: None,
    };
    Ok(path::check(
        &mut manager,
        &input,
        &query,
        &limits,
        probe,
        &mut || 0.0,
    ))
}

fn answer_in(source: &str, names: &[&str], bound: u32) -> Outcome<Answer> {
    check(source, names, None, bound, &mut Silent)?.map_err(text)
}

fn verdict(answer: &Answer) -> &str {
    answer
        .result
        .get("verdict")
        .and_then(Json::as_str)
        .unwrap_or_default()
}

/// A counter modulo 3 with invariants of several shapes.
const COUNTER: &str = r"---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Safe == x < 3
Wide == x \in 0..9
TypeOK == x \in 0..2
Unbounded == x \in Nat
====
";

#[test]
fn the_first_invariant_that_binds_in_configuration_order_is_the_layout() -> Outcome<()> {
    let mut steps = Steps::default();
    let answer = check(COUNTER, &["Safe", "Wide", "TypeOK"], None, 4, &mut steps)?.map_err(text)?;
    assert_eq!(answer.layout, "invariant:Wide");
    assert_eq!(verdict(&answer), "bounded-safe");
    // `Safe` declares no bound; `Wide` binds in a new manager.
    assert_eq!(steps.0.first().map(String::as_str), Some("begin path"));
    assert!(
        steps
            .0
            .get(1)
            .is_some_and(|step| step.starts_with("failed ")),
        "{:?}",
        steps.0
    );
    assert_eq!(&steps.0[2..4], ["fresh", "begin path"], "{:?}", steps.0);
    assert_eq!(steps.0.len(), 4, "{:?}", steps.0);
    let answer = answer_of(&["TypeOK", "Wide"])?;
    assert_eq!(answer.layout, "invariant:TypeOK");
    Ok(())
}

fn answer_of(names: &[&str]) -> Outcome<Answer> {
    answer_in(COUNTER, names, 4)
}

#[test]
fn an_unbounded_invariant_is_passed_over() -> Outcome<()> {
    let answer = answer_of(&["Unbounded", "TypeOK"])?;
    assert_eq!(answer.layout, "invariant:TypeOK");
    assert_eq!(verdict(&answer), "bounded-safe");
    Ok(())
}

#[test]
fn without_a_layout_invariant_the_layout_is_inferred() -> Outcome<()> {
    let answer = answer_of(&["Safe", "Unbounded"])?;
    assert_eq!(answer.layout, "inferred");
    assert_eq!(verdict(&answer), "bounded-safe");
    Ok(())
}

/// `Partial` bounds `x` only.
const PAIR: &str = r"---- MODULE Pair ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = FALSE
Next == x' = (x + 1) % 3 /\ y' = ~y
Partial == x \in 0..2
TypeOK == x \in 0..2 /\ y \in BOOLEAN
====
";

#[test]
fn an_invariant_that_bounds_some_variables_is_passed_over() -> Outcome<()> {
    let answer = answer_in(PAIR, &["Partial", "TypeOK"], 4)?;
    assert_eq!(answer.layout, "invariant:TypeOK");
    let answer = answer_in(PAIR, &["Partial"], 4)?;
    assert_eq!(answer.layout, "inferred");
    assert_eq!(verdict(&answer), "bounded-safe");
    Ok(())
}

/// `Small` looks like a type invariant, but the counter leaves it at
/// depth 3: a safety violation, not a layout.
const TIGHT: &str = r"---- MODULE Tight ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 5
Small == x \in 0..2
====
";

#[test]
fn a_source_outside_the_chosen_layout_hands_the_check_to_an_inferred_layout() -> Outcome<()> {
    let mut steps = Steps::default();
    let answer = check(TIGHT, &["Small"], None, 4, &mut steps)?.map_err(text)?;
    assert_eq!(answer.layout, "inferred");
    assert_eq!(
        answer.result.get("path_depth"),
        Some(&Json::from(3_u64)),
        "{:?}",
        answer.result
    );
    assert!(answer.trace.is_some());
    // The inferred layout binds in a new manager after the refusal.
    let outside = format!("failed {OUTSIDE_LAYOUT}");
    assert_eq!(
        &steps.0[..4],
        ["begin path", outside.as_str(), "fresh", "begin path"],
        "{:?}",
        steps.0
    );
    assert_eq!(
        steps.0.iter().filter(|step| *step == "fresh").count(),
        1,
        "{:?}",
        steps.0
    );
    Ok(())
}

#[test]
fn a_named_layout_invariant_is_the_layout_until_a_step_leaves_it() -> Outcome<()> {
    let mut steps = Steps::default();
    let answer = check(TIGHT, &["Small"], Some("Small"), 4, &mut steps)?.map_err(text)?;
    assert_eq!(answer.layout, "inferred");
    assert_eq!(
        answer.result.get("path_depth"),
        Some(&Json::from(3_u64)),
        "{:?}",
        answer.result
    );
    assert!(answer.trace.is_some());
    assert!(steps.0.iter().any(|step| step == "fresh"), "{:?}", steps.0);
    let answer =
        check(COUNTER, &["Wide", "TypeOK"], Some("TypeOK"), 4, &mut Silent)?.map_err(text)?;
    assert_eq!(answer.layout, "invariant:TypeOK");
    Ok(())
}

/// Limits whose cancel hook fires at poll `at` only, and the polls counted.
/// A record whose only layout the whole-values route reads.
const RECORD: &str = r#"---- MODULE Record ----
VARIABLE r
TypeOK == r \in [s : {"a", "b", "c"}]
Init == TypeOK /\ r = [s |-> "a"]
Next == \/ r.s = "a" /\ r' = [s |-> "b"]
        \/ r.s = "c" /\ r' = [s |-> "d"]
====
"#;

/// The stages, new managers and failures of a check, in order.
#[derive(Default)]
struct Stages(Vec<String>);

impl Probe for Stages {
    fn begin(&mut self, kind: &'static str) {
        self.0.push(format!("begin {kind}"));
    }

    fn stage(&mut self, stage: &'static str) {
        self.0.push(stage.to_owned());
    }

    fn failed(&mut self, error: &Error) {
        self.0.push(format!("failed {error}"));
    }

    fn fresh(&mut self) {
        self.0.push("fresh".to_owned());
    }
}

/// The document of `names` behind a first invariant whose expression the
/// specification does not have.
fn broken(source: &str, names: &[&str]) -> Outcome<SymbolicInput> {
    let mut input = document(source, names)?;
    input.invariants.insert(
        0,
        NamedExpr {
            name: "Broken".to_owned(),
            expr: ExprId(u32::MAX),
        },
    );
    Ok(input)
}

/// A layout candidate that fails with a bug, not a refusal, ends the check
/// where it is read: neither the next candidate nor another route takes
/// the check over.
#[test]
fn a_layout_candidate_bug_ends_the_check() -> Outcome<()> {
    let input = broken(COUNTER, &["Wide", "TypeOK"])?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let query = Query {
        type_invariant: None,
        bounds: &[4],
        k_induction: None,
    };
    let mut stages = Stages::default();
    match path::check(
        &mut manager,
        &input,
        &query,
        &limits,
        &mut stages,
        &mut || 0.0,
    ) {
        Err(Error::Bug(_)) => {}
        Err(other) => return Err(format!("path: {other:?}")),
        Ok(answer) => return Err(format!("path: answered on {}", answer.layout)),
    }
    assert!(
        !stages.0.iter().any(|stage| stage == "fresh"),
        "{:?}",
        stages.0
    );
    for (what, source, names) in [
        ("search", COUNTER, &["Wide", "TypeOK"][..]),
        ("whole values", RECORD, &["TypeOK"][..]),
    ] {
        let input = broken(source, names)?;
        let mut stages = Stages::default();
        match Session::new(Limits::default()).step(&input, &Options::default(), &mut stages) {
            Err(Error::Bug(_)) => {}
            Err(other) => return Err(format!("{what}: {other:?}")),
            Ok(_) => return Err(format!("{what}: answered")),
        }
        let last = stages
            .0
            .iter()
            .rev()
            .find(|stage| !stage.starts_with("failed "));
        assert_eq!(
            last.map(String::as_str),
            Some("layout.types"),
            "{what}: {:?}",
            stages.0
        );
    }
    Ok(())
}
