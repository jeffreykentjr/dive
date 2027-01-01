//! Inferred layouts of property proofs (slice R3).
//!
//! The behavior records answer these models end to end
//! (`conformance/symbolic-behavior/corpus/R3.toml` and the toy-mutex entries
//! of `H1.toml`), and `rows/R3.toml` compares the checker rows of
//! `test_inferred_layout.py`. These tests pin the layouts the trials grow to
//! and the text of every refusal
//! `property_proof.py` raises while it infers a layout.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::input::{InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::model::{Bound, Cx, Model};
use dive_symbolic::packed::checked::CheckedProgram;
use dive_symbolic::packed::lower::{CHECKED_NODE_LIMIT, lower_weighted};
use dive_symbolic::packed::search::{BITSET_EXHAUSTED, Outcome as Found};
use dive_symbolic::packed::word::{Packed, Wide};
use dive_symbolic::property::infer;
use dive_symbolic::property::model::{self, Property};
use dive_symbolic::pyrepr::{self, Key};
use dive_symbolic::value::{Atom, Members, Value};
use dive_symbolic::{Error, Limits};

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
/// `INIT Init`, `NEXT Next` and `INVARIANT Safe`.
fn document(source: &str) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: vec![NamedExpr {
            name: "Safe".to_owned(),
            expr: body(&ir, "Safe")?,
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

/// Binds `source` with an inferred layout for a proof of `Safe`.
fn bind(source: &str) -> Outcome<Result<Bound, Error>> {
    bind_within(source, &Limits::default())
}

fn bind_within(source: &str, limits: &Limits) -> Outcome<Result<Bound, Error>> {
    let doc = document(source)?;
    let mut manager = Manager::new(limits).map_err(text)?;
    Ok(model::bind_property(
        &mut manager,
        &doc,
        None,
        "Safe",
        limits,
    ))
}

fn refusal(source: &str) -> Outcome<String> {
    match bind(source)? {
        Ok(_) => Err("the bind did not refuse".to_owned()),
        Err(Error::Refusal(reason)) => Ok(reason),
        Err(other) => Err(text(other)),
    }
}

/// The bound of each variable, by name, as `repr` texts of the innermost
/// alternatives with the shape around them.
fn layout(bound: &Bound) -> Outcome<Vec<(String, String)>> {
    fn shape(value: &Value) -> Outcome<String> {
        Ok(match value {
            Value::Members(members) => {
                let keys = members
                    .items
                    .keys()
                    .map(pyrepr::repr)
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(text)?;
                format!("{{{}}}", keys.join(", "))
            }
            Value::PowerSet(set) => format!("SUBSET {}", shape(&set.domain)?),
            Value::FunctionSpace(space) => {
                format!("[{} -> {}]", shape(&space.domain)?, shape(&space.codomain)?)
            }
            other => format!("{other:?}"),
        })
    }
    bound
        .model
        .types
        .iter()
        .map(|(var, value)| Ok((bound.model.names[var.index()].clone(), shape(value)?)))
        .collect()
}

const GRANT_TABLE: &str = r#"
---- MODULE GrantTable ----
Peers == {"a","b"}
VARIABLE flags
Init == flags = [p \in Peers |-> FALSE]
Next == \E p \in Peers :
    \/ /\ \A q \in Peers : ~flags[q]
       /\ flags' = [flags EXCEPT ![p] = TRUE]
    \/ /\ flags[p]
       /\ flags' = [flags EXCEPT ![p] = FALSE]
Safe == \A p,q \in Peers : flags[p] /\ flags[q] => p=q
====
"#;

const TOY_MUTEX: &str = r#"
---- MODULE ToyMutex ----
EXTENDS Naturals
Processes == {"p1","p2"}
Max == 1
VARIABLES isLocked, criticalSection, globalVar
Init ==
    /\ isLocked = FALSE
    /\ criticalSection = {}
    /\ globalVar = 0
EnterCS(proc) ==
    /\ isLocked = FALSE
    /\ isLocked' = TRUE
    /\ criticalSection' = criticalSection \cup {proc}
    /\ UNCHANGED <<globalVar>>
InCS(proc) ==
    /\ proc \in criticalSection
    /\ globalVar < Max
    /\ globalVar' = globalVar + 1
    /\ UNCHANGED <<isLocked, criticalSection>>
ExitCS(proc) ==
    /\ proc \in criticalSection
    /\ criticalSection' = criticalSection \ {proc}
    /\ isLocked' = FALSE
    /\ UNCHANGED <<globalVar>>
Next == \E proc \in Processes : EnterCS(proc) \/ InCS(proc) \/ ExitCS(proc)
Safe == \A p,q \in Processes : (p \in criticalSection /\ q \in criticalSection) => (p = q)
====
"#;

#[test]
fn a_closed_init_layout_binds_in_one_trial() -> Outcome<()> {
    let bound = bind(GRANT_TABLE)?.map_err(text)?;
    assert!(Property::of(&bound).is_some_and(Property::infer_layout));
    assert_eq!(
        layout(&bound)?,
        [(
            "flags".to_owned(),
            "[{('string', 'a'), ('string', 'b')} -> {('boolean', False), ('boolean', True)}]"
                .to_owned()
        )]
    );
    Ok(())
}

#[test]
fn escapes_grow_the_layout_for_the_next_trial() -> Outcome<()> {
    let bound = bind(TOY_MUTEX)?.map_err(text)?;
    assert_eq!(
        layout(&bound)?,
        [
            (
                "isLocked".to_owned(),
                "{('boolean', False), ('boolean', True)}".to_owned()
            ),
            (
                "criticalSection".to_owned(),
                "SUBSET {('string', 'p1'), ('string', 'p2')}".to_owned()
            ),
            (
                "globalVar".to_owned(),
                "{('int', 0), ('int', 1)}".to_owned()
            ),
        ]
    );
    Ok(())
}

#[test]
fn unbounded_assignments_give_up_after_eight_trials() -> Outcome<()> {
    let source = TOY_MUTEX.replace("    /\\ globalVar < Max\n", "");
    let Err(Error::Refusal(reason)) = bind(&source)? else {
        return Err("the bind did not refuse".to_owned());
    };
    assert_eq!(
        reason,
        "cannot certify inferred finite layout: enabled assignment leaves bounds for globalVar"
    );
    // The names are sorted, whatever order the escapes were found in.
    let two = "---- MODULE Two ----\nEXTENDS Naturals\nVARIABLES y, x\nInit == y = 0 /\\ x = 0\n\
               Next == y' = y + 1 /\\ x' = x + 1\nSafe == TRUE\n====\n";
    assert_eq!(
        refusal(two)?,
        "cannot certify inferred finite layout: enabled assignment leaves bounds for x, y"
    );
    Ok(())
}

#[test]
fn every_inference_refusal_carries_python_text() -> Outcome<()> {
    let module = |init: &str, next: &str| {
        format!(
            "---- MODULE Refuse ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == {init}\n\
             Next == {next}\nSafe == TRUE\n====\n"
        )
    };
    let same = "x' = x /\\ y' = y";
    let cases: &[(&str, &str, &str)] = &[
        (
            "x \\in 0..400 /\\ y \\in 0..250",
            same,
            "Init exceeds 100000 expanded witnesses",
        ),
        ("x = 0", same, "incomplete inferred Init layout"),
        (
            "FALSE /\\ x = 0 /\\ y = 0",
            same,
            "no initial values for inferred layout",
        ),
        (
            "x = 0 /\\ y = [{1} -> {0}]",
            same,
            "unsupported value in inferred Init layout",
        ),
        (
            "y = 0 /\\ (x = 0 \\/ x = {1})",
            same,
            "inconsistent shapes in inferred layout",
        ),
        (
            "y = 0 /\\ (x = [i \\in {1} |-> 0] \\/ x = [i \\in {1, 2} |-> 0])",
            same,
            "changing function domain in inferred layout",
        ),
    ];
    for (init, next, expected) in cases {
        assert_eq!(&refusal(&module(init, next))?, expected, "Init == {init}");
    }
    Ok(())
}

/// A field with more than 256 alternatives takes 32768 units of the budget
/// for each when it grows.
#[test]
fn a_wide_field_draws_on_the_budget() -> Outcome<()> {
    let wide = "---- MODULE Wide ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
                Next == \\E i \\in 0..300 : x' = i\nSafe == TRUE\n====\n";
    let cost = 301 * 32_768;
    let limits = Limits::default().with_large_values(cost);
    bind_within(wide, &limits)?.map_err(text)?;
    assert_eq!(limits.large_values_used(), cost);
    let limits = Limits::default().with_large_values(cost - 1);
    match bind_within(wide, &limits)? {
        Err(Error::Refusal(reason)) => assert_eq!(
            reason,
            "inferred layout exceeds 256 alternatives at one field and the budget for larger values"
        ),
        Err(other) => return Err(text(other)),
        Ok(_) => return Err("the bind did not refuse".to_owned()),
    }
    Ok(())
}

/// The two refusals for values `Init` cannot produce over an unbuilt
/// state, checked on the value directly.
#[test]
fn nonground_values_are_refused() -> Outcome<()> {
    let doc = document(
        "---- MODULE Ground ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSafe == TRUE\n====\n",
    )?;
    let limits = Limits::default();
    let mut manager = Manager::with_bits(["b0"], &limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let dialect = Property::new(&doc, None, None);
    let bit = manager.current(Bit(0)).map_err(text)?;
    let truth = manager.constant(true);
    let mut cx = Cx::new(&doc.ir, &mut manager, &mut model, &dialect, &limits);
    let refused = |result: Result<Value, Error>| match result {
        Err(Error::Refusal(reason)) => Ok(reason),
        other => Err(format!("{other:?}")),
    };
    assert_eq!(
        refused(infer::value_layout(&mut cx, &Value::Bool(bit.clone())))?,
        "nonground Boolean in inferred Init layout"
    );
    let atom = Atom::from_iter([(Key::Int(0), bit.clone()), (Key::Int(1), truth.clone())]);
    assert_eq!(
        refused(infer::value_layout(&mut cx, &atom.into()))?,
        "nonground value in inferred Init layout"
    );
    let set = Members::from_iter([(Key::Int(0), bit)]);
    assert_eq!(
        refused(infer::value_layout(&mut cx, &set.into()))?,
        "nonground value in inferred Init layout"
    );
    // A ground set ranges over the subsets of its present members.
    let ground = Members::from_iter([
        (Key::Int(0), truth),
        (Key::Int(1), cx.manager.constant(false)),
    ]);
    let Value::PowerSet(power) = infer::value_layout(&mut cx, &ground.into()).map_err(text)? else {
        return Err("a set's layout is not a powerset".to_owned());
    };
    let Value::Members(domain) = &power.domain else {
        return Err("a powerset without members".to_owned());
    };
    assert_eq!(
        domain.items.keys().cloned().collect::<Vec<_>>(),
        [Key::Int(0)]
    );
    Ok(())
}

/// Sizing a layout costs nothing beside binding the actions over it, so the
/// packed search refuses one that is too wide before it reads `Next`.
#[test]
fn a_packed_layout_is_sized_before_the_actions_are_bound() -> Outcome<()> {
    let refusal = |fields: usize, reached: bool| -> Outcome<String> {
        let input = document(&format!(
            "---- MODULE Wide ----\nEXTENDS Naturals\nVARIABLE f\n\
             Init == f = [i \\in 1..{fields} |-> FALSE]\n\
             Next == \\E n \\in Nat : f' = [f EXCEPT ![1] = n > 1]\n\
             Safe == ~f[1]\n====\n"
        ))?;
        let limits = Limits::default();
        let answer = if reached {
            dive_symbolic::over_reached_packed_layouts(&input, &limits, |cx| Ok(cx.model.width))
        } else {
            dive_symbolic::over_packed_layouts(&input, &limits, |cx| Ok(cx.model.width))
        };
        match answer.map_err(|unanswered| unanswered.error) {
            Err(Error::Refusal(reason)) => Ok(reason),
            other => Err(format!("{other:?}")),
        }
    };
    for (reached, most) in [(false, 63), (true, 512)] {
        let over = most + 1;
        assert_eq!(
            refusal(over, reached)?,
            format!("finite layout exceeds {most} state bits at f ({over} bits so far)")
        );
        // A layout that fits is refused for what `Next` does.
        let fits = refusal(most, reached)?;
        assert!(!fits.contains("finite layout"), "{fits}");
    }
    Ok(())
}

/// The states that take the step have `y = 1`, so `mark` never takes 2. A
/// layout grown by what a layer reaches leaves 2 out, although the guard
/// holds in a reached state. One grown by every encoded state holds it.
#[test]
fn a_layout_grows_by_the_values_reached_under_a_guard() -> Outcome<()> {
    let input = document(
        "---- MODULE Reached ----\nEXTENDS Naturals\nVARIABLES x, y, mark\n\
         Init == x \\in {0, 1} /\\ y \\in {0, 1} /\\ x + y = 1 /\\ mark = 0\n\
         Next == x = 0 /\\ mark = 0 /\\ mark' = 2 + y /\\ UNCHANGED <<x, y>>\n\
         Safe == mark # 2\n====\n",
    )?;
    let limits = Limits::default();
    let search = |cx: &mut Cx<'_>| {
        let (found, _) = CheckedProgram::<u64>::lower(cx)?.search_growing(cx, 1, 100)?;
        let outside = cx.model.invalid_union(cx.manager)?;
        let bits: Vec<_> = cx.model.variables().collect();
        let outside = cx.manager.sat_count(&outside, &bits)?;
        let initial = cx.model.initial.clone();
        let every = cx.manager.constant(true);
        let leaves = [initial, every].map(|states| cx.model.leaves_layout(cx.manager, &states));
        Ok(((cx.model.width, found), outside, leaves))
    };
    let reached = dive_symbolic::over_reached_packed_layouts(&input, &limits, search);
    let encoded = dive_symbolic::over_packed_layouts(&input, &limits, search);
    // The one state that writes 2 is `x = 0 /\ y = 0 /\ mark = 0`. It is
    // not an initial state, though the guard and the predicate each hold in
    // one.
    for (answer, width, writes) in [(reached, 3, true), (encoded, 4, false)] {
        let ((bits, found), outside, leaves) =
            answer.map_err(|unanswered| text(unanswered.error))?;
        assert_eq!(bits, width);
        assert!(matches!(found, Found::Success(_)), "{found:?}");
        assert_eq!(outside, u32::from(writes).into());
        assert_eq!(leaves, [Ok(false), Ok(writes)]);
    }
    Ok(())
}

/// The same with a guard and predicates too large to join: the program then
/// tests the two one after the other. In every reached state where the guard
/// `a = b` holds, `c` and `d` differ in all 8 positions, so only `mark = 9`
/// is reached and the 8 values left out must not count as an exit.
#[test]
fn a_large_guard_alone_is_no_exit() -> Outcome<()> {
    let input = document(
        "---- MODULE Large ----\nEXTENDS Integers, FiniteSets\n\
         VARIABLES a, c, b, d, mark\n\
         Rows == {[i \\in 1..8 |-> (i + k) % 2] : k \\in 0..1}\n\
         Init == /\\ a \\in Rows /\\ b \\in Rows /\\ c \\in Rows /\\ d \\in Rows\n\
         \x20        /\\ mark = 0 /\\ (a # b \\/ c # d)\n\
         Next == /\\ mark = 0 /\\ a = b\n\
         \x20        /\\ mark' = 1 + Cardinality({i \\in 1..8 : c[i] # d[i]})\n\
         \x20        /\\ UNCHANGED <<a, b, c, d>>\n\
         Safe == mark # 1\n====\n",
    )?;
    let answer = dive_symbolic::over_reached_packed_layouts(&input, &Limits::default(), |cx| {
        let (found, _) = CheckedProgram::<u64>::lower(cx)?.search_growing(cx, 1, 100)?;
        let outside = cx.model.invalid_union(cx.manager)?;
        let left = cx.manager.and(&cx.model.initial, &outside)?;
        assert!(cx.manager.is_false(&left) && !cx.manager.is_false(&outside));
        Ok((cx.model.width, found))
    });
    let (bits, found) = answer.map_err(|unanswered| text(unanswered.error))?;
    // Each function is a sequence: a length and 8 elements.
    assert_eq!(bits, 4 * (4 + 8) + 1);
    let Found::Success(counts) = found else {
        return Err(format!("{found:?}"));
    };
    // 12 initial states; the 4 with `a = b` take the step.
    assert_eq!(
        (counts.distinct, counts.generated, counts.depth),
        (16, 16, 2)
    );
    Ok(())
}

/// Each step leaves the layout under a guard of its own, which takes more
/// nodes together with its predicate than apart. Every row reads every
/// diagram of the exits, so small ones are one diagram all the same.
#[test]
fn small_exits_share_a_diagram() -> Outcome<()> {
    // 162 of the 256 functions have 1 to 4 elements TRUE, and 84 of these have
    // `f[1] # f[8]` and change `x`. In the second model no reached state does:
    // 30 and 12 are excluded, and of the 214 others 26 have 3 elements and 16
    // have 2. Of those with 3, 14 do have `f[2] # f[7]`.
    let models = [
        (
            "TRUE",
            "\\E k \\in 1..4 : Size = k /\\ x' = IF f[1] # f[8] THEN k ELSE 0",
            (256 + 84, 256 + 162 + 84, 2),
            vec![(vec![(false, 1)], true), (vec![], false)],
        ),
        (
            "(Size = 3 => f[1] = f[8]) /\\ (Size = 2 => f[2] = f[7])",
            "\\/ Size = 3 /\\ x' = IF f[1] # f[8] THEN 3 ELSE 0\n\
             \x20       \\/ Size = 2 /\\ x' = IF f[2] # f[7] THEN 2 ELSE 0",
            (214, 214 + 26 + 16, 1),
            vec![(vec![(false, 1)], false)],
        ),
    ];
    for (start, steps, expected, layouts) in models {
        let input = document(&format!(
            "---- MODULE Small ----\nEXTENDS Integers, FiniteSets\nVARIABLES f, x\n\
             Size == Cardinality({{i \\in 1..8 : f[i]}})\n\
             Init == f \\in [1..8 -> BOOLEAN] /\\ x = 0 /\\ {start}\n\
             Step == {steps}\n\
             Next == Step /\\ UNCHANGED f\n\
             Safe == x < 5\n====\n"
        ))?;
        // The exits of each layout, and whether an initial state takes one.
        let exits = std::cell::RefCell::new(Vec::new());
        let answer = dive_symbolic::over_reached_packed_layouts(&input, &Limits::default(), |cx| {
            let program = lower_weighted(cx)?;
            let groups = program.replay_program().escape.iter();
            let groups: Vec<_> = groups
                .map(|exit| (exit.guard.is_some(), exit.outside.len()))
                .collect();
            let initial = cx.model.initial.clone();
            let leaves = cx.model.leaves_layout(cx.manager, &initial)?;
            exits.borrow_mut().push((groups, leaves));
            let (found, _) = CheckedProgram::<u64>::lower(cx)?.search_growing(cx, 1, 1000)?;
            Ok(found)
        });
        let found = answer.map_err(|unanswered| text(unanswered.error))?;
        let Found::Success(counts) = found else {
            return Err(format!("{start}: {found:?}"));
        };
        let counts = (counts.distinct, counts.generated, counts.depth);
        assert_eq!(counts, expected, "{start}");
        assert_eq!(exits.into_inner(), layouts, "{start}");
    }
    Ok(())
}

/// A search over any word stops at the caller's row limit, before it keeps
/// one more row.
#[test]
fn a_wide_search_stops_at_its_row_limit() -> Outcome<()> {
    fn search<W: Packed>(fields: usize, rows: u64) -> Outcome<Result<Found, Error>> {
        let input = document(&format!(
            "---- MODULE Wide ----\nEXTENDS Naturals\nVARIABLE f\n\
             Init == f = [i \\in 1..{fields} |-> FALSE]\n\
             Next == \\E n \\in {fields} - 7..{fields} : f' = [f EXCEPT ![n] = ~@]\n\
             Safe == ~f[1]\n====\n"
        ))?;
        let limits = Limits::default();
        let answer = dive_symbolic::over_reached_packed_layouts(&input, &limits, |cx| {
            CheckedProgram::<W>::lower_within(cx, CHECKED_NODE_LIMIT)?.search_growing(cx, 1, rows)
        });
        Ok(answer
            .map(|(found, _)| found)
            .map_err(|unanswered| unanswered.error))
    }
    for (short, enough) in [
        (search::<u64>(60, 255)?, search::<u64>(60, 256)?),
        (search::<u128>(128, 255)?, search::<u128>(128, 256)?),
        (search::<Wide>(512, 255)?, search::<Wide>(512, 256)?),
    ] {
        match short {
            Err(error @ Error::Stopped(_)) => assert_eq!(error.to_string(), BITSET_EXHAUSTED),
            other => return Err(format!("{other:?}")),
        }
        let Ok(Found::Success(counts)) = enough else {
            return Err(format!("{enough:?}"));
        };
        assert_eq!(
            (counts.distinct, counts.generated, counts.depth),
            (256, 1 + 256 * 8, 9)
        );
    }
    Ok(())
}
