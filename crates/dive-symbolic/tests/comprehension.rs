//! `LET`, set filters, set maps and the pair-exclusion shortcut.
//!
//! The differential ladder compares the comprehensions with the Python
//! engine through `assume[i]` and `spec`
//! (`conformance/symbolic-behavior/corpus/E3.toml`). These tests pin what
//! the ladder cannot see: every refusal of the ported range, shapes no
//! exporter writes, the bindings a false guard skips, and the
//! pair-exclusion shortcut, which only runs once the layout is read. The
//! shortcut is checked as `test_fragment.py`'s `check_pair_truth` checks
//! it: against the general quantifier and a brute-force truth table on every
//! state of domains of 0 to 3 members.

use std::any::Any;
use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{Expr, ExprId, Ir, VarId};
use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::dialect::{Base, Dialect};
use dive_symbolic::eval::{self, pair_exclusion};
use dive_symbolic::input::{InputFormat, SymbolicInput};
use dive_symbolic::limits::{ALTERNATIVES, LARGE_VALUES, LARGE_VALUES_SPENT};
use dive_symbolic::model::{Assigned, Cx, Env, Model};
use dive_symbolic::pyrepr::Key;
use dive_symbolic::value::{Atom, Enumeration, Function, Members, Sequence, Value};
use dive_symbolic::{Error, Limits};

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
    let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
    if !analysis.diagnostics().is_empty() {
        return Err(format!("{:?}", analysis.diagnostics()));
    }
    Ok(Arc::new(
        dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?,
    ))
}

fn body(ir: &Ir, name: &str) -> Outcome<ExprId> {
    ir.root_def(name)
        .map(|def| ir.def(def).body)
        .ok_or_else(|| format!("no {name}"))
}

fn document(ir: Arc<Ir>) -> Outcome<SymbolicInput> {
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: Vec::new(),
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

/// A module with one state variable `x` and `defs`.
fn module(defs: &str) -> String {
    format!(
        "---- MODULE M ----\n\
         VARIABLE x\n\
         {defs}\n\
         Init == x = 0\n\
         Next == x' = x\n\
         ====\n"
    )
}

/// Runs `test` with a context over `doc` and `bits` state bits under
/// `dialect`.
fn with_doc<T>(
    doc: &SymbolicInput,
    dialect: &dyn Dialect,
    bits: usize,
    test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>,
) -> Outcome<T> {
    with_limits(doc, dialect, bits, &Limits::default(), test)
}

fn with_limits<T>(
    doc: &SymbolicInput,
    dialect: &dyn Dialect,
    bits: usize,
    limits: &Limits,
    test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>,
) -> Outcome<T> {
    let names: Vec<String> = (0..bits).map(|bit| format!("b{bit}")).collect();
    let mut manager = Manager::with_bits(names, limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut cx = Cx::new(&doc.ir, &mut manager, &mut model, dialect, limits);
    test(&mut cx)
}

fn with_defs<T>(defs: &str, test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>) -> Outcome<T> {
    let doc = document(lower(&module(defs))?)?;
    with_doc(&doc, &Base, 2, test)
}

/// The value of the definition `name` in an empty environment.
fn value(cx: &mut Cx<'_>, name: &str) -> Result<Value, Error> {
    let expr = cx
        .ir
        .root_def(name)
        .map(|def| cx.ir.def(def).body)
        .ok_or_else(|| Error::Bug(format!("no {name}")))?;
    eval::eval(cx, expr, &Env::default(), &Assigned::new())
}

fn refusal<T: std::fmt::Debug>(result: Result<T, Error>) -> Outcome<String> {
    match result {
        Err(Error::Refusal(reason)) => Ok(reason),
        other => Err(format!("expected a refusal: {other:?}")),
    }
}

fn truth(cx: &mut Cx<'_>, name: &str) -> Outcome<bool> {
    match value(cx, name).map_err(text)? {
        Value::Bool(f) if cx.manager.is_true(&f) => Ok(true),
        Value::Bool(f) if cx.manager.is_false(&f) => Ok(false),
        other => Err(format!("{name} is not a constant Boolean: {other:?}")),
    }
}

fn members(cx: &mut Cx<'_>, name: &str) -> Outcome<Members> {
    match value(cx, name).map_err(text)? {
        Value::Members(set) => Ok((*set).clone()),
        other => Err(format!("{name} is not a set: {other:?}")),
    }
}

/// The members and whether each belongs, for constant conditions.
fn listing(cx: &Cx<'_>, set: &Members) -> Vec<(Key, bool)> {
    set.items
        .iter()
        .map(|(key, when)| (key.clone(), cx.manager.is_true(when)))
        .collect()
}

fn string(text: &str) -> Key {
    Key::Str(text.to_owned())
}

#[test]
fn let_definitions_see_the_ones_before_them() -> Outcome<()> {
    let defs = r#"
Chain == LET a == 1
             b == {a, 2}
             c == b \cup {3}
         IN c = {1, 2, 3}
Shadow == \A y \in {1} : LET z == {y} IN z = {1}
Nested == LET a == "out" IN LET b == {a} IN b = {"out"}
Named == LET s == {1, 2} IN {v \in s : v /= 2} = {1}
"#;
    with_defs(defs, |cx| {
        for name in ["Chain", "Shadow", "Nested", "Named"] {
            assert!(truth(cx, name)?, "{name}");
        }
        Ok(())
    })
}

/// A `LET` operator with parameters is applied in its own frame, enclosed
/// by the frame of its `LET`, whose names and `@` it reads; a recursive one
/// is refused.
#[test]
fn a_let_operator_is_applied_and_a_recursive_let_is_refused() -> Outcome<()> {
    let defs = r"
Operator == LET f(y) == y IN f(1) = 1
Max == LET m(a, b) == IF a = 2 THEN a ELSE b IN m(2, 1) = 2 /\ m(1, 3) = 3
Captured == \A q \in {1} : LET g(y) == q IN g(2) = 1
AtInLet == [[p \in {1} |-> 1] EXCEPT ![1] = LET h(y) == @ IN h(2)][1] = 1
Recursive == LET RECURSIVE r(_)
                 r(y) == r(y)
             IN TRUE
First == LET a == {[p \in {0} |-> 1]}
             g(y) == y
         IN TRUE
";
    with_defs(defs, |cx| {
        assert!(truth(cx, "Operator")?, "Operator");
        assert!(truth(cx, "Max")?, "Max");
        assert!(truth(cx, "Captured")?, "Captured");
        // A LET operator written in an update reads that update's `@`.
        assert!(truth(cx, "AtInLet")?, "AtInLet");
        assert_eq!(
            refusal(value(cx, "Recursive"))?,
            "non-value or recursive LET"
        );
        // The definitions are read in order: the first one's refusal wins.
        assert_eq!(refusal(value(cx, "First"))?, "set of nonscalars");
        Ok(())
    })
}

#[test]
fn a_filter_keeps_its_domain_order_and_enumeration() -> Outcome<()> {
    let defs = r#"
Filter == {v \in {3, 1, 2} : v /= 1}
Names == {v \in {"b", "a"} : TRUE}
Empty == {v \in {} : TRUE}
Holds == {v \in {1, 2, 3} : v = 2 \/ v = 3} = {3, 2}
"#;
    with_defs(defs, |cx| {
        let set = members(cx, "Filter")?;
        assert_eq!(
            listing(cx, &set),
            [
                (Key::Int(3), true),
                (Key::Int(1), false),
                (Key::Int(2), true)
            ]
        );
        // The filter keeps the domain's enumeration: a literal is reducible.
        assert_eq!(set.enumeration, Enumeration::Reducible);
        let names = members(cx, "Names")?;
        assert_eq!(
            listing(cx, &names),
            [(string("b"), true), (string("a"), true)]
        );
        assert!(members(cx, "Empty")?.items.is_empty());
        assert!(truth(cx, "Holds")?);
        Ok(())
    })
}

#[test]
fn a_filter_over_state_keeps_the_domain_conditions() -> Outcome<()> {
    with_defs("Filter == {v \\in x : v /= 2}", |cx| {
        cx.model.reading_init = false;
        let bit = cx.manager.current(Bit(0)).map_err(text)?;
        let truth = cx.manager.constant(true);
        let domain = Members::new(
            [(Key::Int(1), bit.clone()), (Key::Int(2), truth)],
            Enumeration::Unique,
        );
        cx.model.state.insert(VarId(0), domain.into());
        let set = members(cx, "Filter")?;
        assert_eq!(set.enumeration, Enumeration::Unique);
        let keys: Vec<&Key> = set.items.keys().collect();
        assert_eq!(keys, [&Key::Int(1), &Key::Int(2)]);
        assert_eq!(set.items.get(&Key::Int(1)), Some(&bit));
        assert!(
            set.items
                .get(&Key::Int(2))
                .is_some_and(|when| cx.manager.is_false(when))
        );
        Ok(())
    })
}

/// A binding whose guard is false is skipped: the predicate or element
/// would refuse if it were evaluated, and its member does not appear.
#[test]
fn a_false_binding_is_never_evaluated() -> Outcome<()> {
    let defs = r#"
Domain == {1, 2} \cap {1}
Filter == {v \in Domain : IF v = 2 THEN {{1}} = {} ELSE TRUE}
Map == {IF v = 2 THEN {{1}} ELSE "one" : v \in Domain}
"#;
    with_defs(defs, |cx| {
        let domain = members(cx, "Domain")?;
        assert_eq!(
            listing(cx, &domain),
            [(Key::Int(1), true), (Key::Int(2), false)]
        );
        let filter = members(cx, "Filter")?;
        assert_eq!(listing(cx, &filter), [(Key::Int(1), true)]);
        let map = members(cx, "Map")?;
        assert_eq!(listing(cx, &map), [(string("one"), true)]);
        Ok(())
    })
}

#[test]
fn a_map_collects_alternatives_in_first_order() -> Outcome<()> {
    let defs = r#"
Map == {IF v = 2 THEN "even" ELSE "odd" : v \in {1, 2, 3}}
Same == {v : v \in {3, 1, 3}}
Holds == {IF v THEN 1 ELSE 0 : v \in {TRUE, FALSE}} = {0, 1}
"#;
    with_defs(defs, |cx| {
        let map = members(cx, "Map")?;
        assert_eq!(
            listing(cx, &map),
            [(string("odd"), true), (string("even"), true)]
        );
        // A mapped set is an explicit enumeration.
        assert_eq!(map.enumeration, Enumeration::Reducible);
        let same = members(cx, "Same")?;
        assert_eq!(
            listing(cx, &same),
            [(Key::Int(3), true), (Key::Int(1), true)]
        );
        assert!(truth(cx, "Holds")?);
        Ok(())
    })
}

/// A map's member is there under the disjunction of the bindings that
/// produce it.
#[test]
fn a_map_over_state_joins_the_conditions() -> Outcome<()> {
    with_defs("Map == {IF v = 3 THEN 0 ELSE 1 : v \\in x}", |cx| {
        cx.model.reading_init = false;
        let first = cx.manager.current(Bit(0)).map_err(text)?;
        let second = cx.manager.current(Bit(1)).map_err(text)?;
        let truth = cx.manager.constant(true);
        let domain = Members::new(
            [
                (Key::Int(1), first.clone()),
                (Key::Int(2), second.clone()),
                (Key::Int(3), truth.clone()),
            ],
            Enumeration::Unique,
        );
        cx.model.state.insert(VarId(0), domain.into());
        let map = members(cx, "Map")?;
        let either = cx.manager.or(&first, &second).map_err(text)?;
        let keys: Vec<&Key> = map.items.keys().collect();
        assert_eq!(keys, [&Key::Int(1), &Key::Int(0)]);
        assert_eq!(map.items.get(&Key::Int(1)), Some(&either));
        assert_eq!(map.items.get(&Key::Int(0)), Some(&truth));
        Ok(())
    })
}

/// A function on `1..n` is the tuple of its values: a set map yields
/// tuples, a filter over `[1..n -> S]` ranges over them, and the empty
/// function is `<<>>`.
#[test]
fn functions_on_one_to_n_are_read_as_tuples() -> Outcome<()> {
    let defs = r"
TupleMapped == {[p \in {1} |-> v] : v \in {1}} = {<<1>>}
TupleFilter == {f \in [{1, 2} -> {1, 2}] : f[1] # f[2]} = {<<1, 2>>, <<2, 1>>}
EmptyTuple == [i \in {} |-> 1] = <<>>
";
    with_defs(defs, |cx| {
        for name in ["TupleMapped", "TupleFilter", "EmptyTuple"] {
            assert!(truth(cx, name)?, "{name}");
        }
        Ok(())
    })
}

#[test]
fn every_comprehension_refusal_has_its_python_text() -> Outcome<()> {
    let defs = r"
NonAtomic == {f \in [{2} -> [{3} -> {2}]] : TRUE}
TupleFilter == {<<a, b>> \in {1, 2} : TRUE}
Compound == {[p \in {2} |-> v] : v \in {1}}
Boolean == {v = 1 : v \in {1}}
TwoBinders == {v : v \in {1}, w \in {2}}
TupleMap == {a : <<a, b>> \in {1}}
MapDomain == {v : v \in [{3} -> {2}]}
NotBoolean == {v \in {1} : 2}
Large == {v : v \in {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} \cup {11}}
";
    with_defs(defs, |cx| {
        for (name, reason) in [
            ("NonAtomic", "filter over a non-atomic set"),
            (
                "TupleFilter",
                "tuple binder arity differs from domain element",
            ),
            ("Compound", "set map of compound values"),
            ("Boolean", "set map of compound values"),
            ("TupleMap", "tuple binder arity differs from domain element"),
            ("MapDomain", "set map of compound values"),
            ("NotBoolean", "expected a Boolean expression"),
        ] {
            assert_eq!(refusal(value(cx, name))?, reason, "{name}");
        }
        assert_eq!(members(cx, "Large")?.items.len(), 11);
        assert_eq!(members(cx, "TwoBinders")?.items.len(), 1);
        Ok(())
    })
}

/// A set member that is a set is the scalar of its members in `repr` order,
/// and a bound element of a set of sets is the set itself.
#[test]
fn sets_of_sets_hold_their_members_as_scalars() -> Outcome<()> {
    let defs = r"
Mapped == {{1, 2} \ {v} : v \in {1, 2}}
Listed == {{2, 1}, {}}
Bound == \A r \in Mapped : r \subseteq {1, 2} /\ r \cup {3} # {3}
Family == {2} \in Mapped /\ {1, 2} \notin Mapped /\ {} \in Listed
Index == [r \in Mapped |-> r \cup {0}][{1}] = {0, 1}
Flat == {1} \in {1, 2}
";
    with_defs(defs, |cx| {
        let subset = |keys: &[i64]| Key::Subset(keys.iter().map(|&k| Key::Int(k)).collect());
        let mapped = members(cx, "Mapped")?;
        assert_eq!(
            listing(cx, &mapped),
            [(subset(&[2]), true), (subset(&[1]), true)]
        );
        let listed = members(cx, "Listed")?;
        assert_eq!(
            listing(cx, &listed),
            [(subset(&[1, 2]), true), (subset(&[]), true)]
        );
        for name in ["Bound", "Family", "Index"] {
            assert!(truth(cx, name)?, "{name}");
        }
        assert_eq!(
            refusal(value(cx, "Flat"))?,
            "set membership requires a finite family of sets"
        );
        Ok(())
    })
}

/// No exporter writes a filter without a domain; the IR can.
#[test]
fn an_unbounded_filter_is_refused() -> Outcome<()> {
    let ir = lower(&module("Filter == {v \\in {1} : TRUE}"))?;
    let filter = body(&ir, "Filter")?;
    let mut json = serde_json::to_value(&*ir).map_err(|error| error.to_string())?;
    let domain = json
        .pointer_mut(&format!("/exprs/{}/expr/SetFilter/bound/domain", filter.0))
        .ok_or("no filter node")?;
    *domain = serde_json::Value::Null;
    let ir: Ir = serde_json::from_value(json).map_err(|error| error.to_string())?;
    let doc = document(Arc::new(ir))?;
    with_doc(&doc, &Base, 2, |cx| {
        assert_eq!(refusal(value(cx, "Filter"))?, "unbounded set filter");
        Ok(())
    })
}

#[test]
fn a_filter_over_too_many_bindings_is_refused() -> Outcome<()> {
    let doc = document(lower(&module(
        "Filter == {v \\in x : TRUE}\nMap == {v : v \\in x}",
    ))?)?;
    let limits = Limits::default().with_large_values(32 * 100_001 - 1);
    with_limits(&doc, &Base, 2, &limits, |cx| {
        cx.model.reading_init = false;
        let truth = cx.manager.constant(true);
        let domain = Members::new(
            (0..100_001).map(|index| (Key::Int(index), truth.clone())),
            Enumeration::Unique,
        );
        cx.model.state.insert(VarId(0), domain.into());
        for name in ["Filter", "Map"] {
            assert_eq!(
                refusal(value(cx, name))?,
                "quantifier exceeds 100000 bindings and the budget for larger values",
                "{name}"
            );
        }
        Ok(())
    })
}

/// The set of a constant definition is read once. One that reads a variable
/// is read each time, also where the variable has one value.
#[test]
fn a_constant_set_is_read_once() -> Outcome<()> {
    let defs = "Fixed == {p \\in (0..128) \\X (0..127) : p[1] = p[2]}\n\
                Moving == {p \\in (0..128) \\X (0..127) : p[1] = p[2] /\\ x \\in {1}}\n\
                FixedTwice == Fixed = Fixed\nMovingTwice == Moving = Moving";
    let doc = document(lower(&sequence_module(defs))?)?;
    let used = |name: &str| {
        with_limits(&doc, &Base, 2, &Limits::default(), |cx| {
            cx.model.reading_init = false;
            let state = Atom::from_iter([(Key::Int(1), cx.manager.constant(true))]);
            cx.model.state.insert(VarId(0), state.into());
            match name {
                "Fixed" | "Moving" => {
                    value(cx, name).map_err(text)?;
                }
                _ => assert!(truth(cx, name)?),
            }
            Ok(cx.limits.large_values_used())
        })
    };
    let once = used("Fixed")?;
    assert!(once > 0);
    assert_eq!(used("FixedTwice")?, once);
    assert_eq!(used("Moving")?, once);
    assert_eq!(used("MovingTwice")?, 2 * once);
    Ok(())
}

/// `Init` and `Next` share the set of a constant definition, unless a set
/// operation in it is read differently where `Init` enumerates it.
#[test]
fn init_and_next_share_a_constant_set() -> Outcome<()> {
    let defs = "Fixed == {p \\in (0..128) \\X (0..127) : p[1] = p[2]}\n\
                Joined == {p \\in (0..128) \\X (0..127) : p[1] = p[2]} \\cup {}\n\
                ReadFixed == Fixed\nReadJoined == Joined";
    let doc = document(lower(&sequence_module(defs))?)?;
    let used = |name: &str, modes: &[bool]| {
        with_limits(&doc, &Base, 2, &Limits::default(), |cx| {
            for &init in modes {
                cx.model.reading_init = init;
                value(cx, name).map_err(text)?;
            }
            Ok(cx.limits.large_values_used())
        })
    };
    let once = used("ReadFixed", &[true])?;
    assert!(once > 0);
    assert_eq!(used("ReadFixed", &[true, false])?, once);
    let once = used("ReadJoined", &[true])?;
    assert_eq!(used("ReadJoined", &[true, true])?, once);
    assert!(used("ReadJoined", &[true, false])? > once);
    Ok(())
}

/// A set whose configured replacement uses the set it replaces is read each
/// time. A replacement that does not is read once.
#[test]
fn a_replacement_that_uses_what_it_replaces_is_read_each_time() -> Outcome<()> {
    let filter = "{p \\in (0..128) \\X (0..127) : p[1] = p[2]}";
    let defs = format!(
        "Set == {{}}\n\
         Calls == IF 1 = 1 THEN {filter} ELSE Set\n\
         Plain == IF 1 = 1 THEN {filter} ELSE {{}}\n\
         Once == Set = {{}}\nTwice == Set = {{}} \\/ Set = {{}}"
    );
    let ir = lower(&sequence_module(&defs))?;
    let set = ir.root_def("Set").ok_or("no Set")?;
    let used = |replacement: &str, name: &str| {
        let to = ir.root_def(replacement).ok_or("no replacement")?;
        let replaced = ir.with_redirects(&[(set, to)]).ok_or("no redirect")?;
        let doc = document(Arc::new(replaced))?;
        with_limits(&doc, &Base, 2, &Limits::default(), |cx| {
            cx.model.reading_init = false;
            assert!(!truth(cx, name)?);
            Ok(cx.limits.large_values_used())
        })
    };
    let once = used("Plain", "Once")?;
    assert!(once > 0);
    assert_eq!(used("Plain", "Twice")?, once);
    assert_eq!(used("Calls", "Once")?, once);
    assert_eq!(used("Calls", "Twice")?, 2 * once);
    Ok(())
}

// The pair-exclusion shortcut.

/// The general quantifier: `test_fragment.py`'s `Cartesian`.
struct Cartesian;

impl Dialect for Cartesian {
    fn kind(&self) -> &'static str {
        "source"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn pair_exclusion(&self) -> bool {
        false
    }
}

const PAIR_TRUTH: &str = r#"---- MODULE M ----
CONSTANTS Ids, Left
VARIABLES f, g
Init == f = [i \in Left |-> 0] /\ g = [i \in Ids |-> 0]
Next == UNCHANGED <<f, g>>
Separate == \A i, j \in Ids : ~(f[i] = 1 /\ 1 = g[j])
Swapped == \A i, j \in Ids : ~(0 = g[j] /\ f[i] = 1)
OneTable == \A i, j \in Ids : ~(f[j] = 0 /\ f[i] = 1)
SameSlot == \A i, j \in Ids : ~(f[i] = 1 /\ g[i] = 1)
UnequalSlots == \A i, j \in Ids : ~(i /= j /\ f[i] = 1 /\ g[j] = 1)
BadType == \A i, j \in Ids : ~(f[i] = 2 /\ g[j] = "yes")
Primed == \A i, j \in Ids : ~(f'[i] = 1 /\ g[j] = 1)
Exists == \E i, j \in Ids : ~(f[i] = 1 /\ g[j] = 1)
Literal == \A i, j \in {"a"} : ~(f[i] = 1 /\ g[j] = 1)
Captured == \A k \in Ids : \A i, j \in Ids : ~(f[k] = 1 /\ g[j] = 1)
====
"#;

/// The shapes `pair_exclusion` takes, and the ones it leaves to the
/// general quantifier.
const FACTORED: [&str; 3] = ["Separate", "Swapped", "OneTable"];
const GENERAL: [&str; 6] = [
    "SameSlot",
    "UnequalSlots",
    "Primed",
    "Exists",
    "Literal",
    "Captured",
];

fn model_set(cx: &Cx<'_>, names: &[String]) -> Value {
    let truth = cx.manager.constant(true);
    Members::new(
        names
            .iter()
            .map(|name| (Key::Model(name.clone()), truth.clone())),
        Enumeration::Reducible,
    )
    .into()
}

fn ids(size: usize) -> Vec<String> {
    ["a", "b", "c"][..size]
        .iter()
        .map(|&name| name.to_owned())
        .collect()
}

/// Binds the constants `Ids` and `Left`, and the tables `f` over `left`
/// and `g` over `ids`, each entry `{0, 1}` on its own state bit (`f`'s
/// first). The layout bounds each table by `[domain -> {0, 1}]`.
fn bind_tables(cx: &mut Cx<'_>, ids: &[String], left: &[String]) -> Outcome<()> {
    let mut constants = Vec::new();
    for &decl in cx.ir.consts() {
        let name = cx.ir.decl(decl).name.clone();
        constants.push(Some(match name.as_str() {
            "Ids" => model_set(cx, ids),
            "Left" => model_set(cx, left),
            other => return Err(format!("unexpected constant {other}")),
        }));
    }
    cx.model.constants = constants;
    cx.model.reading_init = false;
    let truth = cx.manager.constant(true);
    let bits: Members = Members::new(
        [(Key::Int(0), truth.clone()), (Key::Int(1), truth)],
        Enumeration::Reducible,
    );
    let mut next = 0;
    for (var, domain) in [(VarId(0), left), (VarId(1), ids)] {
        let mut table = Function::default();
        for name in domain {
            let bit = cx.manager.current(Bit(next)).map_err(text)?;
            next += 1;
            let off = cx.manager.not(&bit).map_err(text)?;
            let entry = Atom::from_iter([(Key::Int(0), off), (Key::Int(1), bit)]);
            table.0.insert(Key::Model(name.clone()), entry.into());
        }
        cx.model.state.insert(var, table.into());
        let space = Value::function_space(model_set(cx, domain), bits.clone().into());
        cx.model.types.insert(var, space);
    }
    Ok(())
}

/// Whether `pair_exclusion` answers the quantifier `name`.
fn factored(cx: &mut Cx<'_>, name: &str) -> Outcome<bool> {
    let quant = body(cx.ir, name)?;
    let Expr::Quant { kind, bounds, body } = &cx.ir.node(quant).expr else {
        return Err(format!("{name} is not a quantifier"));
    };
    let answer =
        pair_exclusion::pair_exclusion(cx, *kind, bounds, *body, &Env::default(), &Assigned::new())
            .map_err(text)?;
    Ok(answer.is_some())
}

fn property(cx: &mut Cx<'_>, name: &str) -> Outcome<dive_symbolic::bdd::Bdd> {
    match value(cx, name).map_err(text)? {
        Value::Bool(f) => Ok(f),
        other => Err(format!("{name} is not Boolean: {other:?}")),
    }
}

/// `check_pair_truth`: on every state of tables over 0 to 3 indices, the
/// shortcut, the general quantifier and the definition agree.
#[test]
fn the_shortcut_agrees_with_the_general_quantifier_on_every_state() -> Outcome<()> {
    let doc = document(lower(PAIR_TRUTH)?)?;
    for size in 0..4 {
        let names = ids(size);
        let mut answers = Vec::new();
        for dialect in [&Base as &dyn Dialect, &Cartesian] {
            answers.push(with_doc(&doc, dialect, 2 * size, |cx| {
                bind_tables(cx, &names, &names)?;
                if dialect.pair_exclusion() {
                    for name in FACTORED {
                        assert!(factored(cx, name)?, "{name} at size {size}");
                    }
                    for name in GENERAL {
                        assert!(!factored(cx, name)?, "{name} at size {size}");
                    }
                }
                let mut table = Vec::new();
                for point in 0..1_u32 << (2 * size) {
                    let assignment: Vec<(Bit, bool)> = (0..2 * size)
                        .map(|bit| {
                            (
                                Bit(u32::try_from(bit).unwrap_or(0)),
                                (point >> bit) & 1 == 1,
                            )
                        })
                        .collect();
                    let f: Vec<bool> = assignment[..size].iter().map(|&(_, on)| on).collect();
                    let g: Vec<bool> = assignment[size..].iter().map(|&(_, on)| on).collect();
                    let pairs = || (0..size).flat_map(|i| (0..size).map(move |j| (i, j)));
                    let expected = [
                        ("Separate", !pairs().any(|(i, j)| f[i] && g[j])),
                        ("Swapped", !pairs().any(|(i, j)| !g[j] && f[i])),
                        ("OneTable", !pairs().any(|(i, j)| !f[j] && f[i])),
                        ("SameSlot", !(0..size).any(|i| f[i] && g[i])),
                        (
                            "UnequalSlots",
                            !pairs().any(|(i, j)| i != j && f[i] && g[j]),
                        ),
                    ];
                    for (name, answer) in expected {
                        let whole = property(cx, name)?;
                        let at = cx.manager.restrict(&whole, &assignment).map_err(text)?;
                        assert!(
                            cx.manager.is_true(&at) || cx.manager.is_false(&at),
                            "{name} is not decided by the tables"
                        );
                        assert_eq!(cx.manager.is_true(&at), answer, "{name} at {point:b}");
                        table.push(answer);
                    }
                }
                Ok(table)
            })?);
        }
        assert_eq!(answers[0], answers[1], "size {size}");
    }
    Ok(())
}

/// An incomparable literal in the second test refuses although the first
/// test is never true, and a table without an index of the domain is
/// undefined there: the shortcut does not apply and the general quantifier
/// refuses. On an empty domain nothing is evaluated.
#[test]
fn the_shortcut_refuses_what_the_general_quantifier_refuses() -> Outcome<()> {
    let doc = document(lower(PAIR_TRUTH)?)?;
    let two = ids(2);
    for dialect in [&Base as &dyn Dialect, &Cartesian] {
        with_doc(&doc, dialect, 4, |cx| {
            bind_tables(cx, &two, &two)?;
            assert_eq!(refusal(value(cx, "BadType"))?, "incomparable finite values");
            Ok(())
        })?;
        with_doc(&doc, dialect, 3, |cx| {
            bind_tables(cx, &two, &ids(1))?;
            assert!(!factored(cx, "Separate")?);
            assert_eq!(
                refusal(value(cx, "Separate"))?,
                "index outside finite function domain"
            );
            Ok(())
        })?;
        with_doc(&doc, dialect, 0, |cx| {
            bind_tables(cx, &[], &[])?;
            assert!(truth(cx, "BadType")?);
            Ok(())
        })?;
    }
    Ok(())
}

/// Binds `Ids` and `Left` to `size` integers and both tables to constant
/// zero over them.
fn bind_wide(cx: &mut Cx<'_>, size: i64) {
    let truth = cx.manager.constant(true);
    let domain: Value = Members::new(
        (0..size).map(|index| (Key::Int(index), truth.clone())),
        Enumeration::Reducible,
    )
    .into();
    cx.model.constants = vec![Some(domain.clone()), Some(domain.clone())];
    cx.model.reading_init = false;
    let zero: Value = Atom::from_iter([(Key::Int(0), truth.clone())]).into();
    let table: Function = (0..size)
        .map(|index| (Key::Int(index), zero.clone()))
        .collect();
    let codomain: Value = Members::new(
        [(Key::Int(0), truth.clone()), (Key::Int(1), truth)],
        Enumeration::Reducible,
    )
    .into();
    for var in [VarId(0), VarId(1)] {
        cx.model.state.insert(var, table.clone().into());
        cx.model
            .types
            .insert(var, Value::function_space(domain.clone(), codomain.clone()));
    }
}

/// The shortcut costs `2n` bindings where the general quantifier costs
/// `n^2`, and past 100000 the budget is charged for that cost.
#[test]
fn the_shortcut_limit_is_on_two_scans() -> Outcome<()> {
    let doc = document(lower(PAIR_TRUTH)?)?;
    let limit = "quantifier exceeds 100000 bindings and the budget for larger values";
    // 400^2 = 160000 pairs, 800 scanned entries.
    let limits = Limits::default().with_large_values(32 * 160_000 - 1);
    with_limits(&doc, &Cartesian, 0, &limits, |cx| {
        bind_wide(cx, 400);
        assert_eq!(refusal(value(cx, "Separate"))?, limit);
        Ok(())
    })?;
    let limits = Limits::default().with_large_values(32 * 100_002);
    with_limits(&doc, &Base, 0, &limits, |cx| {
        bind_wide(cx, 400);
        assert!(truth(cx, "Separate")?);
        // 2 * 50000 bindings cost nothing.
        bind_wide(cx, 50_000);
        assert!(truth(cx, "Separate")?);
        assert_eq!(cx.limits.large_values_used(), 0);
        bind_wide(cx, 50_001);
        assert!(truth(cx, "Separate")?);
        assert_eq!(cx.limits.large_values_used(), 32 * 100_002);
        assert_eq!(refusal(value(cx, "Separate"))?, limit);
        Ok(())
    })
}

/// While `Init` or the layout is read, the quantifier is evaluated the
/// general way, so its size limit is the general one.
#[test]
fn the_shortcut_is_not_tried_while_init_is_read() -> Outcome<()> {
    let doc = document(lower(PAIR_TRUTH)?)?;
    let limits = Limits::default().with_large_values(32 * 160_000 - 1);
    with_limits(&doc, &Base, 0, &limits, |cx| {
        bind_wide(cx, 400);
        cx.model.reading_init = true;
        assert_eq!(
            refusal(value(cx, "Separate"))?,
            "quantifier exceeds 100000 bindings and the budget for larger values"
        );
        Ok(())
    })
}

/// The differences `fixtures/declared/E3.toml` declares from the Python engine.
const DECLARED: &str = include_str!("fixtures/declared/E3.toml");

/// Declared difference `pair-exclusion-shape`: where Python's shortcut fails
/// on a layout type it cannot read (a variable without a type, a function
/// space whose domain has no keys), Rust leaves the quantifier to the
/// general evaluation, which answers.
#[test]
fn an_unreadable_layout_type_leaves_the_quantifier_to_the_general_evaluation() -> Outcome<()> {
    assert!(
        DECLARED.contains("id = \"pair-exclusion-shape\""),
        "fixtures/declared/E3.toml does not declare pair-exclusion-shape"
    );
    let doc = document(lower(PAIR_TRUTH)?)?;
    let two = ids(2);
    with_doc(&doc, &Base, 4, |cx| {
        bind_tables(cx, &two, &two)?;
        let expected = property(cx, "Separate")?;
        // `f` without a type: Python's KeyError.
        let typed = cx.model.types.remove(&VarId(0)).ok_or("no type for f")?;
        assert!(!factored(cx, "Separate")?);
        assert_eq!(property(cx, "Separate")?, expected);
        // `f` over `SUBSET Ids`: Python's AttributeError on `.keys()`.
        let Value::FunctionSpace(space) = typed else {
            return Err("f is not typed by a function space".to_owned());
        };
        let unkeyed = Value::function_space(
            Value::powerset(space.domain.clone()),
            space.codomain.clone(),
        );
        cx.model.types.insert(VarId(0), unkeyed);
        assert!(!factored(cx, "Separate")?);
        assert_eq!(property(cx, "Separate")?, expected);
        Ok(())
    })
}

/// A module with one state variable `x`, the `Sequences` and `FiniteSets`
/// operators and `defs`.
fn sequence_module(defs: &str) -> String {
    format!(
        "---- MODULE M ----\n\
         EXTENDS Naturals, Sequences, FiniteSets\n\
         VARIABLE x\n\
         {defs}\n\
         Init == x = <<>>\n\
         Next == x' = x\n\
         ====\n"
    )
}

/// A structural sequence: `lengths` with their conditions, and each
/// position's alternatives under the condition TRUE.
fn structural(cx: &mut Cx<'_>, lengths: &[(i64, Bdd)], slots: &[&[i64]]) -> Value {
    let truth = cx.manager.constant(true);
    Sequence {
        len: lengths
            .iter()
            .map(|(length, when)| (Key::Int(*length), when.clone()))
            .collect(),
        slots: slots
            .iter()
            .map(|keys| {
                Value::from(
                    keys.iter()
                        .map(|&key| (Key::Int(key), truth.clone()))
                        .collect::<Atom>(),
                )
            })
            .collect(),
    }
    .into()
}

fn tuple(keys: &[i64]) -> Key {
    Key::Tuple(keys.iter().map(|&key| Key::Int(key)).collect())
}

/// A set map whose element is a structural sequence holds each tuple once,
/// under the disjunction of the bindings that give it, so equal sequences
/// from two bindings are one member in the states where they are equal.
/// Sequences of different lengths, the empty one too, are different
/// members.
#[test]
fn a_set_map_of_sequences_holds_each_tuple_once() -> Outcome<()> {
    let defs = r"
Twice == {IF v = 1 \/ Len(x) = 1 THEN x ELSE Tail(x) : v \in {1, 2}}
Counted == Cardinality(Twice)
Listed == Twice = {<<1>>}
Lengths == {IF v = 1 THEN Tail(x) ELSE x : v \in {1, 2}}
Empty == <<>> \in Lengths
";
    let doc = document(lower(&sequence_module(defs))?)?;
    with_doc(&doc, &Base, 2, |cx| {
        cx.model.reading_init = false;
        // x = <<1>> where b0 holds, <<1, 2>> elsewhere.
        let one = cx.manager.current(Bit(0)).map_err(text)?;
        let two = cx.manager.not(&one).map_err(text)?;
        let x = structural(cx, &[(1, one.clone()), (2, two.clone())], &[&[1], &[2]]);
        cx.model.state.insert(VarId(0), x);
        let twice = members(cx, "Twice")?;
        assert_eq!(twice.items.len(), 3);
        assert_eq!(twice.items.get(&tuple(&[1])), Some(&one));
        assert_eq!(twice.items.get(&tuple(&[1, 2])), Some(&two));
        assert_eq!(twice.items.get(&tuple(&[2])), Some(&two));
        let Value::Atom(counted) = value(cx, "Counted").map_err(text)? else {
            return Err("Cardinality is not a scalar".to_owned());
        };
        assert_eq!(counted.0.get(&Key::Int(1)), Some(&one));
        assert_eq!(counted.0.get(&Key::Int(2)), Some(&two));
        match value(cx, "Listed").map_err(text)? {
            Value::Bool(listed) => assert_eq!(listed, one),
            other => return Err(format!("Listed: {other:?}")),
        }
        let lengths = members(cx, "Lengths")?;
        assert_eq!(lengths.items.len(), 4);
        for (keys, when) in [(&[][..], &one), (&[2], &two), (&[1], &one), (&[1, 2], &two)] {
            assert_eq!(lengths.items.get(&tuple(keys)), Some(when), "{keys:?}");
        }
        match value(cx, "Empty").map_err(text)? {
            Value::Bool(empty) => assert_eq!(empty, one),
            other => return Err(format!("Empty: {other:?}")),
        }
        Ok(())
    })
}

/// An element with more than [`ALTERNATIVES`] tuple alternatives draws on the
/// check's budget for large values: `Append(x, 0)` over a first position of
/// `n` values has `n` alternatives.
#[test]
fn a_set_map_element_past_16384_alternatives_draws_on_the_budget() -> Outcome<()> {
    assert_eq!(ALTERNATIVES, 16_384);
    let module = sequence_module(r"Mapped == {Append(x, 0) : v \in {1}}");
    let doc = document(lower(&module)?)?;
    for (n, budget) in [
        (16_383_i64, 0),
        (16_384, 0),
        (16_385, 0),
        (16_385, LARGE_VALUES),
    ] {
        let limits = Limits::default().with_large_values(budget);
        with_limits(&doc, &Base, 2, &limits, |cx| {
            cx.model.reading_init = false;
            let truth = cx.manager.constant(true);
            let values: Vec<i64> = (0..n).collect();
            let x = structural(cx, &[(1, truth)], &[&values]);
            cx.model.state.insert(VarId(0), x);
            if n <= 16_384 || budget > 0 {
                let expected = usize::try_from(n).map_err(|error| error.to_string())?;
                assert_eq!(members(cx, "Mapped")?.items.len(), expected);
            } else {
                assert_eq!(
                    refusal(value(cx, "Mapped"))?,
                    format!("sequence operator exceeds 16384 alternatives{LARGE_VALUES_SPENT}")
                );
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// A mapped set whose elements are of different kinds has a size TLA+
/// leaves open (ADR 0172), so it refuses as a set literal does; one of a
/// single kind is built.
#[test]
fn a_mapped_set_of_mixed_kinds_refuses() -> Outcome<()> {
    let defs = r#"
Mixed == {IF i = 1 THEN "a" ELSE i : i \in {1, 2}}
Same == {IF i = 1 THEN 3 ELSE i : i \in {1, 2}} = {2, 3}
"#;
    with_defs(defs, |cx| {
        assert_eq!(refusal(value(cx, "Mixed"))?, "incomparable finite values");
        assert!(truth(cx, "Same")?, "Same");
        Ok(())
    })
}
