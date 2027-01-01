//! Witness enumeration and lowering to bits.
//!
//! The differential ladder compares `init`, `constraint`, `property[i]` and
//! `witness[i]` with the Python engine on the corpus
//! (`conformance/symbolic-behavior/corpus/K4.toml` holds the action shapes
//! of `test_fragment.py`'s `check_action_guards`). These tests pin the
//! generated counts TLC reports for those shapes and every refusal of the
//! ported range (`engine.py` `branches`, `initial_choices`,
//! `action_alternatives`, `encode`, `layout_escape`, `build_initial`, and
//! the witness-limit checks of `SourceModel.__init__`),
//! including the ones no exporter can reach, through a dialect that feeds
//! the walk what the base evaluator never produces.

use std::any::Any;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::allocate::{Plan, TableOrder};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::bind::{self, Request};
use dive_symbolic::branches::{self, Call};
use dive_symbolic::dialect::{Base, Dialect, EmitBranch};
use dive_symbolic::input::{Constant, InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::model::{Assigned, Bits, Bound, Cx, Env, Model};
use dive_symbolic::pyjson::Json;
use dive_symbolic::pyrepr::Key;
use dive_symbolic::value::{Atom, Enumeration, Members, Value};
use dive_symbolic::{Error, Limits, Options, Session};
use serde_json::json;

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

/// A document of `source` with `TypeInvariant` as its one invariant and
/// `constants` in declaration order.
fn document(source: &str, constants: &[serde_json::Value]) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: constants.iter().cloned().map(Constant::Value).collect(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: vec![NamedExpr {
            name: "TypeInvariant".to_owned(),
            expr: body(&ir, "TypeInvariant")?,
        }],
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: None,
        ir,
    })
}

fn model(name: &str) -> serde_json::Value {
    json!({ "model": name })
}

fn models(names: &[&str]) -> serde_json::Value {
    json!({ "set": names.iter().map(|name| model(name)).collect::<Vec<_>>() })
}

/// The constants of [`PAINT`] and [`PAINT_OTHER`]: `Colors = {red, blue}`,
/// `A = red`, `B = blue` (and `Other = green`).
fn paint_constants() -> Vec<serde_json::Value> {
    vec![
        models(&["red", "blue"]),
        model("red"),
        model("blue"),
        model("green"),
    ]
}

/// Binds `doc` as a source model under a search plan.
fn bind_with(doc: &SymbolicInput) -> Result<Bound, Error> {
    bind_limited(doc, &Limits::default())
}

/// [`bind_with`] under `limits`.
fn bind_limited(doc: &SymbolicInput, limits: &Limits) -> Result<Bound, Error> {
    let limits = limits.clone();
    let mut manager = Manager::new(&limits)?;
    let request = Request {
        input: doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    bind::step(&mut manager, &request, &limits)
}

/// The refusal reason of binding `source`.
fn refusal(source: &str) -> Outcome<String> {
    let doc = document(source, &paint_constants())?;
    match bind_with(&doc) {
        Err(Error::Refusal(reason)) => Ok(reason),
        Err(other) => Err(format!("expected a refusal, got {other:?}")),
        Ok(_) => Err("expected a refusal, the model bound".to_owned()),
    }
}

/// The Paint module of `check_action_guards` with `Next == ACTION`.
const PAINT: &str = r"---- MODULE Paint ----
CONSTANTS Colors, A, B, Other
VARIABLES x, got
TypeInvariant == x \in Colors /\ got \subseteq Colors
Init == x = A /\ got = {}
G == TRUE \/ TRUE
StateGuard == x = x \/ x = x
Identity(p) == p
Forced(p) == /\ p = TRUE
             /\ p
             /\ UNCHANGED <<x, got>>
Twice(p) == p /\ p
Next == ACTION
====
";

fn paint(action: &str) -> String {
    PAINT.replace("ACTION", action)
}

const KEEP: &str = r"UNCHANGED <<x, got>>";
const GUARD: &str = r"(TRUE \/ TRUE)";
const STATE_GUARD: &str = r"(x = A \/ x \in Colors)";
const SOME: &str = r"(\E i \in Colors : i \in Colors)";

/// The action shapes of `check_action_guards` with the generated count the
/// pinned TLC reports, or none where the symbolic engine refuses.
fn shapes() -> Vec<(String, Option<u32>)> {
    vec![
        (format!(r"{KEEP} \/ {KEEP}"), Some(3)),
        (format!(r"{STATE_GUARD} /\ {KEEP}"), Some(3)),
        (
            format!(r"UNCHANGED x /\ ({STATE_GUARD} /\ UNCHANGED got)"),
            Some(3),
        ),
        (format!(r"({STATE_GUARD} /\ {KEEP}) \/ {KEEP}"), Some(4)),
        (format!(r"{KEEP} /\ {STATE_GUARD}"), Some(2)),
        (format!(r"StateGuard /\ {KEEP}"), Some(3)),
        (format!(r"({STATE_GUARD} = TRUE) /\ {KEEP}"), Some(2)),
        (format!(r"\E i \in Colors : {KEEP}"), Some(3)),
        (format!(r"{KEEP} /\ ((TRUE \/ TRUE) = TRUE)"), Some(2)),
        (format!(r"{GUARD} /\ {KEEP}"), Some(3)),
        (format!(r"{SOME} /\ {KEEP}"), Some(3)),
        (format!(r"{KEEP} /\ {GUARD}"), Some(2)),
        (format!(r"{KEEP} /\ {SOME}"), Some(2)),
        (format!(r"G /\ {KEEP}"), Some(2)),
        (
            format!(r"([i \in Colors |-> {GUARD}])[A] /\ {KEEP}"),
            Some(3),
        ),
        (format!(r"Identity({GUARD}) /\ {KEEP}"), Some(3)),
        (format!(r"Twice((x=x \/ x=x)) /\ {KEEP}"), Some(5)),
        (format!(r"(LET y == {GUARD} IN y) /\ {KEEP}"), Some(3)),
        (format!(r"(LET y == G IN y) /\ {KEEP}"), Some(2)),
        (format!(r"(\E b \in {{TRUE}} : b) /\ {KEEP}"), Some(2)),
        (
            format!(r"(IF x=x THEN {GUARD} ELSE FALSE) /\ {KEEP}"),
            Some(3),
        ),
        (format!(r"(x=x => {GUARD}) /\ {KEEP}"), Some(3)),
        (format!(r"(x = A \/ (TRUE /\ {GUARD})) /\ {KEEP}"), Some(4)),
        (format!(r"(\A i \in Colors : {GUARD}) /\ {KEEP}"), Some(5)),
        (format!(r"UNCHANGED x /\ {GUARD} /\ UNCHANGED got"), Some(3)),
        (format!(r"UNCHANGED x /\ UNCHANGED got /\ {GUARD}"), Some(2)),
    ]
}

/// The states TLC would count: the search's `generated`.
fn generated(doc: &SymbolicInput) -> Outcome<u32> {
    let mut options = Options::default();
    options.type_invariant = Some("TypeInvariant".to_owned());
    let step = Session::new(Limits::default())
        .step(doc, &options)
        .map_err(text)?;
    step.row
        .get("generated")
        .and_then(|count| match count {
            Json::Int(count) => u32::try_from(count).ok(),
            _ => None,
        })
        .ok_or_else(|| format!("no generated count: {:?}", step.row))
}

#[test]
fn action_guard_shapes_have_tlc_generated_counts() -> Outcome<()> {
    for (action, expected) in shapes() {
        let doc = document(&paint(&action), &paint_constants())?;
        let result = bind_with(&doc);
        match (expected, result) {
            (Some(expected), Ok(bound)) => {
                // One initial state, a self-loop: TLC counts the initial
                // state and every enabled witness.
                assert_eq!(bound.model.initial_generated, 1_u32.into(), "{action}");
                assert_eq!(generated(&doc)?, expected, "{action}");
            }
            (None, Err(Error::Refusal(reason))) => {
                assert!(reason.contains("action guard"), "{action}: {reason}");
            }
            (wanted, other) => {
                return Err(format!(
                    "{action}: expected {wanted:?}, got {:?}",
                    other.map(|_| ())
                ));
            }
        }
    }
    Ok(())
}

/// How many witnesses the walk finds for the guard `Guard` of `source`.
fn guard_witnesses(source: &str) -> Outcome<usize> {
    let doc = document(source, &[])?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let request = Request {
        input: &doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let mut bound = bind::step(&mut manager, &request, &limits).map_err(text)?;
    let guard = manager.constant(true);
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
    );
    let call = Call {
        expr: body(&doc.ir, "Guard")?,
        env: &Env::default(),
        init: false,
        guard,
        assigned: &Assigned::new(),
        action_conjunct: true,
    };
    let mut found = 0;
    branches::base(&mut cx, &call, &mut |_, _, _| {
        found += 1;
        Ok(())
    })
    .map_err(text)?;
    Ok(found)
}

/// An element may be in the state's set or not. That must not double the
/// witnesses for each of the 24 elements: only a body with several
/// witnesses of its own does.
#[test]
fn a_universal_guard_does_not_split_on_which_elements_are_present() -> Outcome<()> {
    for (guard, expected) in [
        (r"\A i \in s : ~(i = 3)", 1),
        (r"\A i, j \in s : (i = j + 1 => i = 2)", 1),
        (r"\A i \in s : (i = 1 \/ i \in s)", 2),
        (r"\A i \in s : (i \in {1, 2} \/ i \in s)", 4),
    ] {
        let source = format!(
            r"---- MODULE Present ----
EXTENDS Naturals
VARIABLE s
TypeInvariant == s \subseteq 1..24
Init == s = {{}}
Guard == {guard}
Next == s' = s
====
"
        );
        assert_eq!(guard_witnesses(&source)?, expected, "{guard}");
    }
    Ok(())
}

/// Fourteen elements with two overlapping witnesses each give up to 2^14
/// equal steps. They are kept as one guard for each number of steps a state
/// can have, 1, 2, 4 up to 2^14, and none is lost.
#[test]
fn overlapping_witnesses_of_a_universal_guard_are_counted_not_listed() -> Outcome<()> {
    let doc = document(
        r"---- MODULE Overlap ----
EXTENDS Naturals
VARIABLES x, s, acked
TypeInvariant == x \in 0..1 /\ s \subseteq 1..14 /\ acked \subseteq 1..14
Init == x = 0 /\ s = {} /\ acked = {}
Next == /\ \A i \in s : (i \in acked \/ x = 1)
        /\ x' = 1 - x
        /\ s' = s
        /\ acked' = acked
====
",
        &[],
    )?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let request = Request {
        input: &doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let bound = bind::step(&mut manager, &request, &limits).map_err(text)?;
    assert_eq!(bound.model.effects.values().sum::<u64>(), 1 << 14);
    assert_eq!(bound.model.effects.len(), 15);
    Ok(())
}

#[test]
fn a_literal_record_field_is_one_guard() -> Outcome<()> {
    for guard in [
        "[a |-> TRUE, b |-> 2].a",
        r"[a |-> x = A \/ x = A].a",
        r"[a |-> \E i \in Colors : TRUE].a",
        "[outer |-> [a |-> TRUE]].outer.a",
    ] {
        let action = format!(r"{guard} /\ {KEEP}");
        let doc = document(&paint(&action), &paint_constants())?;
        assert_eq!(generated(&doc)?, 2, "{action}");
    }
    // An unselected field is evaluated too.
    let action = format!(r"[a |-> TRUE, b |-> 1 \div 0].a /\ {KEEP}");
    let source = paint(&action).replace("CONSTANTS", "EXTENDS Naturals\nCONSTANTS");
    assert!(refusal(&source)?.contains("division by zero"));
    // The body of a function selected from a literal has a witness for each
    // alternative that holds at the argument, as pinned TLC counts them.
    for (body, argument, expected) in [
        (GUARD, "A", 3),
        (r"i = A \/ i \in Colors", "A", 3),
        (r"i = A \/ i \in Colors", "B", 2),
        (r"TRUE \/ TRUE \/ TRUE", "A", 4),
    ] {
        let action = format!(r"[a |-> [i \in Colors |-> {body}]].a[{argument}] /\ {KEEP}");
        let doc = document(&paint(&action), &paint_constants())?;
        assert_eq!(generated(&doc)?, expected, "{action}");
    }
    // Green is outside the domain: an evaluation error in TLC.
    let outside = format!(r"[a |-> [i \in Colors |-> {GUARD}]].a[Other] /\ {KEEP}");
    assert_eq!(
        refusal(&paint(&outside))?,
        "function applied outside its domain"
    );
    Ok(())
}

#[test]
fn a_function_field_read_contributes_one_witness_per_enabled_arm() -> Outcome<()> {
    let source = include_str!("fixtures/stored-guard/StoredGuard.tla");
    let doc = document(source, &[model("Key")])?;
    let bound = bind_with(&doc).map_err(text)?;
    assert_eq!(bound.model.initial_generated, 1_u32.into());
    // The initial state and one witness for each enabled arm.
    assert_eq!(generated(&doc)?, 3);
    Ok(())
}

#[test]
fn a_forced_formal_still_expands_in_action_position() -> Outcome<()> {
    // D-047. TLC reuses the Boolean forced by the first comparison and
    // generates two states. The canonical walk keeps both witnesses.
    let doc = document(
        &paint(&format!("Forced({STATE_GUARD})")),
        &paint_constants(),
    )?;
    assert_eq!(generated(&doc)?, 3);
    Ok(())
}

#[test]
fn refused_action_shapes_name_the_python_reason() -> Outcome<()> {
    let cases = [
        (
            format!(r"([i \in Colors |-> {GUARD}])[Other] /\ {KEEP}"),
            "function applied outside its domain",
        ),
        (
            format!(r"CASE x = A -> {KEEP}"),
            "CASE with no conditions true",
        ),
    ];
    for (action, reason) in cases {
        assert_eq!(refusal(&paint(&action))?, reason, "{action}");
    }
    Ok(())
}

/// A second primed assignment, or `UNCHANGED` of an assigned variable, is a
/// test of the value assigned, as TLC reads it.
#[test]
fn a_repeated_assignment_is_a_test() -> Outcome<()> {
    for action in [
        r"x' = A /\ UNCHANGED <<got, <<x>>>>",
        r"x' = A /\ x' = B /\ UNCHANGED got",
        r"x' = A /\ UNCHANGED <<got, x>>",
    ] {
        let doc = document(&paint(action), &paint_constants())?;
        bind_with(&doc).map_err(text)?;
    }
    Ok(())
}

#[test]
fn walk_refusals() -> Outcome<()> {
    let cases = [
        (
            paint(r"(1 + 1) /\ UNCHANGED <<x, got>>")
                .replace("CONSTANTS", "EXTENDS Naturals\nCONSTANTS"),
            "expected a Boolean expression",
        ),
        (
            paint(KEEP).replace(
                "Init == x = A /\\ got = {}",
                "Init == x = A /\\ got = {} /\\ UNCHANGED x",
            ),
            "UNCHANGED in Init",
        ),
        (paint(r"UNCHANGED <<x, A>>"), "UNCHANGED of non-variable"),
        (
            paint(r"UNCHANGED <<x, <<got, A>>>>"),
            "UNCHANGED of non-variable",
        ),
        (
            paint(r"(\E i \in Colors : x = i) \/ UNCHANGED <<x, got>>"),
            "choice without assignment in action guard",
        ),
        (
            paint(r"(x = A) \/ UNCHANGED <<x, got>>"),
            "choice without assignment in action guard",
        ),
    ];
    for (source, reason) in cases {
        assert_eq!(refusal(&source)?, reason, "{source}");
    }
    Ok(())
}

#[test]
fn init_choices_need_a_certified_enumeration() -> Outcome<()> {
    // The core evaluator never hands `Init` an uncertified set (the lazy
    // sets come from records and comprehensions), so the walk's choice
    // function is called directly.
    let doc = document(&paint(KEEP), &paint_constants())?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut cx = Cx::new(&doc.ir, &mut manager, &mut model, &Base, &limits);
    let truth = cx.manager.constant(true);
    let red = Key::Model("red".to_owned());
    let lazy: Value = Members::new([(red.clone(), truth.clone())], Enumeration::Unproved).into();
    let unique: Value = Members::new([(red.clone(), truth.clone())], Enumeration::Unique).into();
    let atom: Value = Atom::from_iter([(red, truth)]).into();
    let mut offered = 0;
    let mut count = |_: &mut Cx<'_>, _, _| {
        offered += 1;
        Ok(())
    };
    let reason = |result: Result<(), Error>| match result {
        Err(Error::Refusal(reason)) => Ok(reason),
        other => Err(format!("expected a refusal: {other:?}")),
    };
    assert_eq!(
        reason(branches::initial_choices(&mut cx, &lazy, &mut count))?,
        "Init membership may enumerate duplicate witnesses in a lazy set"
    );
    assert_eq!(
        reason(branches::initial_choices(&mut cx, &atom, &mut count))?,
        "Init choice over a non-atomic set"
    );
    branches::initial_choices(&mut cx, &unique, &mut count).map_err(text)?;
    assert_eq!(offered, 1);
    Ok(())
}

/// The states that take a branch with no value for a variable are recorded,
/// for the search to test.
#[test]
fn an_open_branch_is_recorded_with_its_states() -> Outcome<()> {
    for (action, recorded) in [
        (r"x = A /\ x' = A", true),
        (r"x = A /\ x # A /\ x' = A", false),
        (r"x' = A /\ got' = {}", false),
    ] {
        let doc = document(&paint(action), &paint_constants())?;
        let bound = bind_with(&doc).map_err(text)?;
        let partials: Vec<&String> = bound.model.action_partials.keys().collect();
        let expected: &[&str] = if recorded {
            &["incomplete state assignment"]
        } else {
            &[]
        };
        assert_eq!(partials, expected, "{action}");
    }
    Ok(())
}

#[test]
fn encoding_refusals() -> Outcome<()> {
    let table = r"---- MODULE Table ----
CONSTANTS Colors, A, B, Other
VARIABLES f, x, got
TypeInvariant == f \in [Colors -> Colors] /\ x \in Colors /\ got \subseteq Colors
Init == f = [c \in Colors |-> A] /\ x = A /\ got = {}
Next == ACTION
====
";
    let cases = [
        (
            r"f' = [c \in {A} |-> A] /\ UNCHANGED <<x, got>>",
            "function domain mismatch",
        ),
        (
            r"f' = A /\ UNCHANGED <<x, got>>",
            "function domain mismatch",
        ),
        (r"got' = A /\ UNCHANGED <<f, x>>", "expected a finite set"),
        (
            r"got' = {Other} /\ UNCHANGED <<f, x>>",
            "set assignment outside finite layout",
        ),
        (
            r"x' = Other /\ UNCHANGED <<f, got>>",
            "scalar assignment outside finite layout",
        ),
        (
            r"x' = {A} /\ UNCHANGED <<f, got>>",
            "scalar assignment outside finite layout",
        ),
        (
            r"f' = [f EXCEPT ![A] = Other] /\ UNCHANGED <<x, got>>",
            "scalar assignment outside finite layout",
        ),
    ];
    for (action, reason) in cases {
        assert_eq!(
            refusal(&table.replace("ACTION", action))?,
            reason,
            "{action}"
        );
    }
    // In Init, a value outside the layout is refused the same way.
    let init = table
        .replace("x = A /\\", "x = Other /\\")
        .replace("ACTION", "UNCHANGED <<f, x, got>>");
    assert_eq!(refusal(&init)?, "scalar assignment outside finite layout");
    Ok(())
}

#[test]
fn an_unchanged_field_is_not_encoded() -> Outcome<()> {
    // `x' = x` reuses the layout's own value: the witness changes nothing.
    // An EXCEPT keeps the untouched entries of the table.
    let source = r"---- MODULE Keep ----
CONSTANTS Colors, A, B, Other
VARIABLES f, x
TypeInvariant == f \in [Colors -> Colors] /\ x \in Colors
Init == f = [c \in Colors |-> A] /\ x = A
Next == f' = [f EXCEPT ![A] = B] /\ x' = x
====
";
    let doc = document(source, &paint_constants())?;
    let bound = bind_with(&doc).map_err(text)?;
    assert_eq!(bound.model.width, 3);
    Ok(())
}

/// A dialect whose walk emits `witnesses`: the guard is bit 0 when
/// `symbolic_guard`, and the encoding is a function of bit 0 when
/// `symbolic_bits`; otherwise both are TRUE and the encoding is empty.
struct Feeder {
    init: usize,
    next: usize,
    symbolic_guard: bool,
    symbolic_bits: bool,
}

impl Dialect for Feeder {
    fn kind(&self) -> &'static str {
        "source"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn branches(
        &self,
        cx: &mut Cx<'_>,
        call: &Call<'_>,
        emit: &mut EmitBranch<'_>,
    ) -> Result<bool, Error> {
        let count = if call.init { self.init } else { self.next };
        let guard = if call.init && self.symbolic_guard {
            cx.manager.current(Bit(0))?
        } else {
            cx.manager.constant(true)
        };
        for _ in 0..count {
            emit(cx, guard.clone(), &Assigned::new())?;
        }
        Ok(true)
    }

    fn encode(
        &self,
        cx: &mut Cx<'_>,
        _assigned: &Assigned,
        _guard: Option<&dive_symbolic::bdd::Bdd>,
    ) -> Result<Option<Bits>, Error> {
        let mut bits = Bits::new();
        if self.symbolic_bits {
            bits.insert(Bit(0), cx.manager.current(Bit(0))?);
        }
        Ok(Some(bits))
    }
}

#[test]
fn empty_initial_predicates_generate_no_states() -> Outcome<()> {
    for init in [r"x = A /\ x = B", r"FALSE /\ x = A"] {
        let source = paint(KEEP).replace("Init == x = A", &format!("Init == {init}"));
        let doc = document(&source, &paint_constants())?;
        assert_eq!(generated(&doc)?, 0, "{source}");
    }
    Ok(())
}

/// The refusal or initial count of a one-variable model with `dialect`.
fn fed(dialect: Feeder) -> Outcome<String> {
    let source = r"---- MODULE Fed ----
VARIABLE x
TypeInvariant == x \in {TRUE, FALSE}
Init == x = TRUE
Next == UNCHANGED x
====
";
    let doc = document(source, &[])?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let request = Request {
        input: &doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let plan = Plan {
        order_by_path: false,
        table_order: Some(TableOrder::Inner),
        state_bit_limit: bind::SEARCH_BIT_LIMIT,
        conjuncts: false,
    };
    match bind::source_model(&mut manager, &request, Box::new(dialect), &plan, &limits) {
        Err(Error::Refusal(reason)) => Ok(reason),
        Err(other) => Err(format!("expected a refusal, got {other:?}")),
        Ok(bound) => Ok(format!("generated {}", bound.model.initial_generated)),
    }
}

#[test]
fn initial_and_witness_limits() -> Outcome<()> {
    let feeder = |init, next, symbolic_guard, symbolic_bits| Feeder {
        init,
        next,
        symbolic_guard,
        symbolic_bits,
    };
    assert_eq!(
        fed(feeder(100_001, 1, false, false))?,
        "Init exceeds 100000 expanded witnesses"
    );
    assert_eq!(fed(feeder(1, 1, true, false))?, "nonconstant Init guard");
    assert_eq!(fed(feeder(1, 1, false, true))?, "nonground Init");
    assert_eq!(fed(feeder(0, 1, false, false))?, "generated 0");
    assert_eq!(
        fed(feeder(1, 100_001, false, false))?,
        "transition exceeds 100000 expanded action witnesses"
    );
    Ok(())
}

/// How a bind ended, in a form that crosses threads.
fn outcome(result: Result<Bound, Error>) -> String {
    match result {
        Ok(bound) => format!("bound {} actions", bound.model.action_effects.len()),
        Err(error) => format!("{error:?}"),
    }
}

/// Binds `doc` under `limits` on a thread with `stack` bytes of stack.
fn bind_on(doc: &SymbolicInput, limits: &Limits, stack: usize) -> Outcome<String> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(stack)
            .spawn_scoped(scope, || outcome(bind_limited(doc, limits)))
            .map_err(|error| error.to_string())?
            .join()
            .map_err(|_| "the bind thread panicked".to_owned())
    })
}

/// Paint with `n` extra `/\ TRUE` conjuncts in `Init` or in `Next`.
fn long_conjunction(n: usize, in_init: bool) -> String {
    let tail = "\n        /\\ TRUE".repeat(n);
    if in_init {
        paint(KEEP).replace(
            "Init == x = A /\\ got = {}",
            &format!("Init == /\\ x = A\n        /\\ got = {{}}{tail}"),
        )
    } else {
        paint(&format!("/\\ UNCHANGED <<x, got>>{tail}"))
    }
}

const STACK_REFUSAL: &str = dive_symbolic::limits::CALLER_STACK_REFUSAL;

/// The differences `fixtures/declared/K4.toml` declares from the Python engine.
const DECLARED: &str = include_str!("fixtures/declared/K4.toml");

/// Declared difference `long-conjunction`: Python refuses a conjunction of a
/// few thousand items with an accidental `RecursionError`; the walk binds it
/// while the engine stack holds and refuses by name past it, never
/// overflowing.
#[test]
fn long_conjunctions_bind_on_the_engine_stack_or_refuse_by_name() -> Outcome<()> {
    assert!(DECLARED.contains("id = \"long-conjunction\""));
    for (n, in_init) in [(10_000, false), (10_000, true), (50_000, false)] {
        let doc = document(&long_conjunction(n, in_init), &paint_constants())?;
        let got = dive_symbolic::limits::on_engine_stack(|| {
            outcome(bind_limited(&doc, &Limits::default()))
        })
        .map_err(text)?;
        // A debug build reaches the engine stack's budget before 50000.
        assert!(
            got == "bound 1 actions" || got.contains(dive_symbolic::limits::ENGINE_STACK_REFUSAL),
            "{n} conjuncts (Init {in_init}): {got}"
        );
        if n == 10_000 {
            assert_eq!(got, "bound 1 actions", "{n} conjuncts (Init {in_init})");
        }
    }
    Ok(())
}

#[test]
fn deep_walks_refuse_by_name_on_a_small_stack() -> Outcome<()> {
    const SMALL: usize = 2 << 20;
    // A flat conjunction off the engine stack stops at the caller's budget.
    let doc = document(&long_conjunction(10_000, false), &paint_constants())?;
    let got = bind_on(&doc, &Limits::default(), SMALL)?;
    assert!(got.contains(STACK_REFUSAL), "{got}");
    // Operator calls, LET and \E nest one level each: eight past the depth
    // limit they stop at it.
    let limit = 64;
    let depth = limit + 8;
    let mut calls = format!("D{depth} == UNCHANGED <<x, got>>\n");
    let mut exists = String::new();
    for level in (0..depth).rev() {
        writeln!(calls, "D{level} == D{}", level + 1).map_err(|e| e.to_string())?;
    }
    for level in 0..depth {
        write!(exists, "\\E e{level} \\in {{A}} : ").map_err(|e| e.to_string())?;
    }
    let calls = paint("D0").replace("Next ==", &format!("{calls}Next =="));
    // LET goes through the same `recurse`; its scope (comprehension slice)
    // is not ported yet.
    let exists = paint(&format!("{exists}UNCHANGED <<x, got>>"));
    let limits = Limits::default().with_depth_limit(limit);
    for source in [calls, exists] {
        let doc = document(&source, &paint_constants())?;
        let got = bind_on(&doc, &limits, SMALL)?;
        assert!(
            got.contains("expression nesting exceeds the depth limit"),
            "{got}"
        );
    }
    Ok(())
}

/// A product `Init` over five variables, with `size` values each.
fn product_init(size: usize) -> String {
    let set = format!("0..{}", size - 1);
    let bounds = ["p", "q", "r", "s", "t"].map(|var| format!("{var} \\in {set}"));
    format!(
        "---- MODULE Grid ----
EXTENDS Naturals
VARIABLES p, q, r, s, t
TypeInvariant == {all}
Init == {all}
Next == UNCHANGED <<p, q, r, s, t>>
====
",
        all = bounds.join(" /\\ ")
    )
}

/// Declared difference `large-product-init`: Python refuses every `Init`
/// with more than 100000 witnesses; a product `Init` past the cap binds as
/// a predicate with the product as its generated count. Within the cap,
/// `Init` is enumerated. With the predicate turned off it is enumerated past
/// the cap too, at a cost: without a budget for that it is refused.
#[test]
fn a_large_product_init_binds_as_a_predicate() -> Outcome<()> {
    assert!(DECLARED.contains("id = \"large-product-init\""));
    let initial = |size: usize, limits: &Limits| -> Outcome<String> {
        let doc = document(&product_init(size), &[])?;
        Ok(match bind_limited(&doc, limits) {
            Ok(bound) => bound.model.initial_generated.to_string(),
            Err(error) => format!("{error:?}"),
        })
    };
    let default = Limits::default();
    assert_eq!(initial(11, &default)?, "161051");
    assert_eq!(initial(10, &default)?, "100000");
    let enumerated = Limits::default().with_initial_predicate_above(usize::MAX);
    assert_eq!(initial(11, &enumerated)?, "161051");
    assert_eq!(
        initial(11, &enumerated.clone().with_large_values(0))?,
        "Refusal(\"Init exceeds 100000 expanded witnesses\")"
    );
    let predicate = Limits::default().with_initial_predicate_above(0);
    for size in [1, 2, 3] {
        assert_eq!(initial(size, &predicate)?, initial(size, &enumerated)?);
    }
    Ok(())
}

/// A binding read speculatively as a value must not explore the dormant
/// arm. The same local in action position does explore that arm.
#[test]
fn a_boolean_binding_probes_the_value_and_walks_the_use() -> Outcome<()> {
    let source = r"---- MODULE LazyGuard ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in BOOLEAN
Init == x = TRUE
Probe(v) == TEST
Next == ACTION /\ UNCHANGED x
====";
    for guard in [
        r"(LET v == TRUE \/ 1 \div 0 = 1 IN TEST)",
        r"Probe(TRUE \/ 1 \div 0 = 1)",
    ] {
        let source = source.replace("ACTION", guard);
        let read = document(&source.replace("TEST", "v = TRUE"), &[])?;
        let bound = bind_with(&read).map_err(text)?;
        assert_eq!(bound.model.partials_met, 0, "{guard}");
        assert_eq!(generated(&read)?, 2, "{guard}");
        let action = document(&source.replace("TEST", "v"), &[])?;
        let bound = bind_with(&action).map_err(text)?;
        assert!(bound.model.partials_met > 0, "{guard}");
    }
    Ok(())
}
