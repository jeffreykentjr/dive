//! Records, record sets and field selection.
//!
//! The differential ladder compares the same code with the Python engine
//! through `assume[i]` and `spec` (`conformance/symbolic-behavior/corpus/E2.toml`);
//! these tests pin what the ladder cannot see: every refusal of the ported
//! arms and the order in which they are met, symbolic guards, padding, and
//! the symmetry refusal that sends the bind to value permutation.

use std::any::Any;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;

use dive_ir::{Expr, ExprId, Ir, Slot};
use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::dialect::{Base, Dialect};
use dive_symbolic::eval;
use dive_symbolic::input::{InputFormat, SymbolicInput, Symmetry};
use dive_symbolic::limits::{ALTERNATIVES, LARGE_VALUES_SPENT};
use dive_symbolic::model::{Assigned, Cx, Env, Model};
use dive_symbolic::pyrepr::Key;
use dive_symbolic::value::{Atom, Enumeration, Members, Value};
use dive_symbolic::{Error, Limits};

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn module(defs: &str) -> String {
    format!(
        "---- MODULE Records ----\n\
         CONSTANT C\n\
         VARIABLE x\n\
         {defs}\n\
         Init == x = 0\n\
         Next == x' = x\n\
         ====\n"
    )
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
    let analysis = dive_sema::analyze_source("Records.tla", source, &dive_sema::Options::default());
    Ok(Arc::new(
        dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?,
    ))
}

fn body(ir: &Ir, name: &str) -> Outcome<ExprId> {
    ir.root_def(name)
        .map(|def| ir.def(def).body)
        .ok_or_else(|| format!("no {name}"))
}

fn document(defs: &str) -> Outcome<SymbolicInput> {
    document_of(&module(defs))
}

fn sequence_document(defs: &str) -> Outcome<SymbolicInput> {
    document_of(&module(defs).replace("CONSTANT C", "EXTENDS Sequences\nCONSTANT C"))
}

fn document_of(source: &str) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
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

fn with_doc<T>(
    doc: &SymbolicInput,
    dialect: &dyn Dialect,
    test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>,
) -> Outcome<T> {
    with_limits(doc, dialect, &Limits::default(), test)
}

fn with_limits<T>(
    doc: &SymbolicInput,
    dialect: &dyn Dialect,
    limits: &Limits,
    test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>,
) -> Outcome<T> {
    let mut manager = Manager::with_bits(["b0", "b1"], limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut cx = Cx::new(&doc.ir, &mut manager, &mut model, dialect, limits);
    test(&mut cx)
}

fn with_defs<T>(defs: &str, test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>) -> Outcome<T> {
    with_doc(&document(defs)?, &Base, test)
}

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

fn refusals(defs: &str, expected: &[(&str, &str)]) -> Outcome<()> {
    with_defs(defs, |cx| {
        for (name, reason) in expected {
            assert_eq!(refusal(value(cx, name))?, *reason, "{name}");
        }
        Ok(())
    })
}

fn int(value: i64) -> Key {
    Key::Int(value)
}

fn string(text: &str) -> Key {
    Key::Str(text.to_owned())
}

fn record(fields: &[(&str, Key)]) -> Key {
    Key::Record(
        fields
            .iter()
            .map(|(name, key)| ((*name).to_owned(), key.clone()))
            .collect(),
    )
}

fn ground(cx: &Cx<'_>, keys: &[Key]) -> Vec<(Key, Bdd)> {
    let truth = cx.manager.constant(true);
    keys.iter()
        .map(|key| (key.clone(), truth.clone()))
        .collect()
}

#[test]
fn a_record_is_one_scalar_with_its_fields_sorted_by_name() -> Outcome<()> {
    with_defs(
        r#"Rec == [b |-> 1, a |-> "on", c |-> C]
Get == [b |-> 1, a |-> "on"].a
Equal == [b |-> 1, a |-> 2] = [a |-> 2, b |-> 1]"#,
        |cx| {
            // A model value.
            cx.model.constants = vec![Some(
                Atom::from_iter(ground(cx, &[Key::Model("p1".to_owned())])).into(),
            )];
            let key = record(&[
                ("a", string("on")),
                ("b", int(1)),
                ("c", Key::Model("p1".to_owned())),
            ]);
            let expected: Value = Atom::from_iter(ground(cx, &[key])).into();
            assert_eq!(value(cx, "Rec").map_err(text)?, expected);
            let on: Value = Atom::from_iter(ground(cx, &[string("on")])).into();
            assert_eq!(value(cx, "Get").map_err(text)?, on);
            match value(cx, "Equal").map_err(text)? {
                Value::Bool(truth) => assert!(cx.manager.is_true(&truth)),
                other => return Err(format!("Equal: {other:?}")),
            }
            Ok(())
        },
    )
}

#[test]
fn a_record_set_enumerates_with_the_last_field_fastest() -> Outcome<()> {
    let defs = r#"
Set == [b : {"x", "y"}, a : {1, 2}]
Rebuilt == [a : {1} \cup {2}, b : {"x"}]
Empty == [a : {1, 2}, b : {}]
"#;
    with_defs(defs, |cx| {
        let keys = [
            record(&[("a", int(1)), ("b", string("x"))]),
            record(&[("a", int(1)), ("b", string("y"))]),
            record(&[("a", int(2)), ("b", string("x"))]),
            record(&[("a", int(2)), ("b", string("y"))]),
        ];
        let set = match value(cx, "Set").map_err(text)? {
            Value::Members(set) => set,
            other => return Err(format!("Set: {other:?}")),
        };
        assert_eq!(*set, Members::new(ground(cx, &keys), Enumeration::Unique));
        assert_eq!(set.enumeration, Enumeration::Unique);
        // A field set whose enumeration is unproved leaves the record set
        // unproved.
        cx.model.reading_init = false;
        match value(cx, "Rebuilt").map_err(text)? {
            Value::Members(set) => assert_eq!(set.enumeration, Enumeration::Unproved),
            other => return Err(format!("Rebuilt: {other:?}")),
        }
        match value(cx, "Empty").map_err(text)? {
            Value::Members(set) => {
                assert!(set.items.is_empty());
                assert_eq!(set.enumeration, Enumeration::Unique);
            }
            other => return Err(format!("Empty: {other:?}")),
        }
        Ok(())
    })
}

/// `Sel(r) == r.a` and `Make(v, w) == [a |-> v, b |-> w]` evaluated with
/// their parameters bound to values built here.
#[test]
fn guards_are_conjoined_and_selection_joins_them() -> Outcome<()> {
    let defs = "Sel(r) == r.a\nMake(v, w) == [a |-> v, b |-> w]\nMakeSet(v, w) == [a : v, b : w]";
    with_defs(defs, |cx| {
        let bit = cx.manager.current(Bit(0)).map_err(text)?;
        let other = cx.manager.current(Bit(1)).map_err(text)?;
        let not_bit = cx.manager.not(&bit).map_err(text)?;
        let not_other = cx.manager.not(&other).map_err(text)?;
        let falsity = cx.manager.constant(false);
        let truth = cx.manager.constant(true);
        // [a |-> v, b |-> w] with v in {1 if bit, 2 otherwise} and
        // w in {"x" if other, "y" otherwise, "z" never}.
        let v: Value = Atom::from_iter([(int(1), bit.clone()), (int(2), not_bit.clone())]).into();
        let w: Value = Atom::from_iter([
            (string("x"), other.clone()),
            (string("y"), not_other.clone()),
            (string("z"), falsity.clone()),
        ])
        .into();
        let mut env = Env::default();
        env.locals.insert(Slot(0), v.clone());
        env.locals.insert(Slot(1), w.clone());
        let made = eval::eval(cx, body(cx.ir, "Make")?, &env, &Assigned::new()).map_err(text)?;
        let mut expected = Vec::new();
        for (a, ga) in [(1, &bit), (2, &not_bit)] {
            for (b, gb) in [("x", &other), ("y", &not_other)] {
                let guard = cx.manager.and(ga, gb).map_err(text)?;
                expected.push((record(&[("a", int(a)), ("b", string(b))]), guard));
            }
        }
        assert_eq!(made, Atom::from_iter(expected.clone()).into());
        // Selection: each field value under the join of its records' guards.
        let mut env = Env::default();
        env.locals.insert(Slot(0), made);
        let selected = eval::eval(cx, body(cx.ir, "Sel")?, &env, &Assigned::new()).map_err(text)?;
        let one = cx
            .manager
            .or(&expected[0].1, &expected[1].1)
            .map_err(text)?;
        let two = cx
            .manager
            .or(&expected[2].1, &expected[3].1)
            .map_err(text)?;
        assert_eq!(cx.manager.equiv(&one, &bit).map_err(text)?, truth);
        assert_eq!(
            selected,
            Atom::from_iter([(int(1), one), (int(2), two)]).into()
        );
        // A record set keeps a false member's candidates out the same way.
        let v: Value = Members::new(
            [(int(1), truth.clone()), (int(2), falsity.clone())],
            Enumeration::Unique,
        )
        .into();
        let w: Value = Members::new([(string("x"), bit.clone())], Enumeration::Unproved).into();
        let mut env = Env::default();
        env.locals.insert(Slot(0), v);
        env.locals.insert(Slot(1), w);
        let set = eval::eval(cx, body(cx.ir, "MakeSet")?, &env, &Assigned::new()).map_err(text)?;
        let expected: Value = Members::new(
            [(record(&[("a", int(1)), ("b", string("x"))]), bit.clone())],
            Enumeration::Unproved,
        )
        .into();
        assert_eq!(set, expected);
        match set {
            Value::Members(set) => assert_eq!(set.enumeration, Enumeration::Unproved),
            other => return Err(format!("MakeSet: {other:?}")),
        }
        Ok(())
    })
}

#[test]
fn selection_skips_padding_and_refuses_other_alternatives() -> Outcome<()> {
    with_defs("Sel(r) == r.a", |cx| {
        let bit = cx.manager.current(Bit(0)).map_err(text)?;
        let falsity = cx.manager.constant(false);
        let sel = body(cx.ir, "Sel")?;
        let run = |cx: &mut Cx<'_>, items: Vec<(Key, Bdd)>| {
            let mut env = Env::default();
            env.locals.insert(Slot(0), Atom::from_iter(items).into());
            eval::eval(cx, sel, &env, &Assigned::new())
        };
        let padded = run(
            cx,
            vec![
                (record(&[("a", int(1))]), bit.clone()),
                (Key::Padding(1), falsity.clone()),
            ],
        )
        .map_err(text)?;
        assert_eq!(padded, Atom::from_iter([(int(1), bit.clone())]).into());
        // An alternative that is not a record, or lacks the field, is refused
        // where it is live, and dropped under a false condition: TLC never
        // selects from it there.
        let other = cx.manager.not(&bit).map_err(text)?;
        for (bad, reason) in [
            (int(3), "field selection outside a finite record domain"),
            (record(&[("b", int(1))]), "record lacks field a"),
        ] {
            let items = |guard: &Bdd| {
                vec![
                    (record(&[("a", int(1))]), bit.clone()),
                    (bad.clone(), guard.clone()),
                ]
            };
            assert_eq!(refusal(run(cx, items(&other)))?, reason);
            let dropped = run(cx, items(&falsity)).map_err(text)?;
            assert_eq!(dropped, Atom::from_iter([(int(1), bit.clone())]).into());
        }
        Ok(())
    })
}

/// A Boolean field of a scalar record is the scalar with the alternatives
/// FALSE and TRUE, as `[smoking |-> {r} \cup dealer = Ingredients]` needs.
#[test]
fn a_boolean_field_is_a_scalar_with_both_truth_values() -> Outcome<()> {
    with_defs(
        r"Yes == [a |-> TRUE = TRUE, b |-> 1]
No == [a |-> 1 = 2]
Read == [a |-> 1 = 2].a
Equal == [a |-> 1 = 1] = [a |-> TRUE]",
        |cx| {
            let yes = record(&[("a", Key::Bool(true)), ("b", int(1))]);
            let expected: Value = Atom::from_iter(ground(cx, &[yes])).into();
            assert_eq!(value(cx, "Yes").map_err(text)?, expected);
            let no = record(&[("a", Key::Bool(false))]);
            let expected: Value = Atom::from_iter(ground(cx, &[no])).into();
            assert_eq!(value(cx, "No").map_err(text)?, expected);
            let falsity: Value = Atom::from_iter(ground(cx, &[Key::Bool(false)])).into();
            assert_eq!(value(cx, "Read").map_err(text)?, falsity);
            match value(cx, "Equal").map_err(text)? {
                Value::Bool(truth) => assert!(cx.manager.is_true(&truth)),
                other => return Err(format!("Equal: {other:?}")),
            }
            Ok(())
        },
    )
}

#[test]
fn a_set_of_records_retains_a_set_field_as_one_key() -> Outcome<()> {
    with_defs("SetOf == {[a |-> {1}]}", |cx| {
        let key = record(&[("a", Key::Subset(vec![int(1)]))]);
        let expected = Members::new(ground(cx, &[key]), Enumeration::Reducible);
        assert_eq!(value(cx, "SetOf").map_err(text)?, Value::from(expected));
        Ok(())
    })
}

#[test]
fn a_set_of_records_stores_a_positional_function_as_its_tuple() -> Outcome<()> {
    with_defs(r"SetOfFunction == {[a |-> [i \in {1} |-> 0]]}", |cx| {
        let key = record(&[("a", Key::Tuple(vec![int(0)]))]);
        let expected = Members::new(ground(cx, &[key]), Enumeration::Reducible);
        assert_eq!(
            value(cx, "SetOfFunction").map_err(text)?,
            Value::from(expected)
        );
        Ok(())
    })
}

#[test]
fn every_refusal_carries_the_python_text() -> Outcome<()> {
    let defs = r#"
Selected == {1}.a
Bool == TRUE.a
Scalar == (1).a
Text == "on".a
Lacks == [a |-> 1].c
Other == [a |-> 1].b
Spaces == [a : 1]
SpaceAndScalar == [a : [{1} -> {1}], b : 1]
SpaceAndValue == [a |-> {1}, b |-> [{1} -> {1}]]
Mixed == [a |-> {1}] = [a |-> 1]
SetOfFunction == {[a |-> [i \in {0} |-> 0]]}
Indexed == [p \in {1} |-> 0][[a |-> {1}]]
Scalars == [a |-> {1}] \in [a : {1}]
"#;
    refusals(
        defs,
        &[
            ("Selected", "field selection on a non-record"),
            ("Bool", "field selection on a non-record"),
            ("Scalar", "field selection outside a finite record domain"),
            ("Text", "field selection outside a finite record domain"),
            ("Lacks", "record lacks field c"),
            ("Other", "record lacks field b"),
            ("Spaces", "record fields must have finite scalar values"),
            (
                "SpaceAndScalar",
                "record fields must have finite scalar values",
            ),
            (
                "SpaceAndValue",
                "record fields must have finite scalar values",
            ),
            // A record of a set is never compared with, merged into or
            // looked up among scalar records.
            ("Mixed", "mixed-type equality"),
            ("SetOfFunction", "set of nonscalars"),
            ("Indexed", "index outside finite function domain"),
            ("Scalars", "mixed-type equality"),
        ],
    )
}

/// A record with scalar fields equals the function on its field names, on
/// either side, and is a member of a set of such functions; a function on
/// field names is a member of a set of scalar records. Each answers as
/// `dive check` does.
#[test]
fn a_scalar_record_is_the_function_on_its_fields() -> Outcome<()> {
    let defs = r#"
Equal == [a |-> 1] = [f \in {"a"} |-> 1]
EqualRight == [f \in {"a"} |-> 1] = [a |-> 1]
Unequal == [a |-> 1] = [f \in {"a"} |-> 2]
OtherDomain == [a |-> 1, b |-> 2] = [f \in {"a"} |-> 1]
Differs == [a |-> 1] # [f \in {"a"} |-> 1]
InFunctions == [a |-> 1, b |-> 2] \in [{"a", "b"} -> {1, 2}]
OutsideFunctions == [a |-> 3] \in [{"a"} -> {1, 2}]
OtherFunctions == [a |-> 1] \in [{"b"} -> {1, 2}]
InRecords == [f \in {"a"} |-> 1] \in [a : {1, 2}]
OutsideRecords == [f \in {"a"} |-> 3] \in [a : {1, 2}]
OtherRecords == [f \in {"b"} |-> 1] \in [a : {1, 2}]
InSpace == [a |-> 1, b |-> 2] \in [a : {1}, b : [{} -> {}]]
"#;
    with_defs(defs, |cx| {
        for (name, expected) in [
            ("Equal", true),
            ("EqualRight", true),
            ("Unequal", false),
            ("OtherDomain", false),
            ("Differs", false),
            ("InFunctions", true),
            ("OutsideFunctions", false),
            ("OtherFunctions", false),
            ("InRecords", true),
            ("OutsideRecords", false),
            ("OtherRecords", false),
        ] {
            let Value::Bool(holds) = value(cx, name).map_err(text)? else {
                return Err(format!("{name} is not a Boolean"));
            };
            assert!(
                cx.manager.is_true(&holds) || cx.manager.is_false(&holds),
                "{name}"
            );
            assert_eq!(cx.manager.is_true(&holds), expected, "{name}");
        }
        // A scalar against a function value of a record space is still
        // refused by kind.
        assert!(matches!(value(cx, "InSpace"), Err(Error::Refusal(_))));
        Ok(())
    })
}

#[test]
fn a_record_of_a_set_or_function_is_the_function_on_its_fields() -> Outcome<()> {
    let defs = r#"
Setvalued == [a |-> {1}, b |-> 2]
Nested == [a |-> [p \in {1} |-> p]]
Same == [a |-> {1}, b |-> 2] = [f \in {"a", "b"} |-> IF f = "a" THEN {1} ELSE 2]
Differs == [a |-> {1}, b |-> 2] = [a |-> {2}, b |-> 2]
Selected == [a |-> {1}, b |-> 2].a
Updated == [[a |-> [p \in {1, 2} |-> 0], b |-> {}] EXCEPT !.a[2] = 1, !.b = @ \cup {3}]
InSpace == [a |-> {1}, b |-> 2] \in [a : SUBSET {1, 2}, b : {2}]
InFunctions == [a |-> {1}, b |-> {2}] \in [{"a", "b"} -> SUBSET {1, 2}]
Outside == [a |-> {3}, b |-> 2] \in [a : SUBSET {1, 2}, b : {2}]
OtherFields == [a |-> {1}] \in [a : SUBSET {1}, c : {2}]
"#;
    with_defs(defs, |cx| {
        let truth = cx.manager.constant(true);
        let Value::Function(record) = value(cx, "Setvalued").map_err(text)? else {
            return Err("Setvalued is not a function".to_owned());
        };
        let keys: Vec<Key> = record.0.keys().cloned().collect();
        assert_eq!(keys, [Key::Str("a".into()), Key::Str("b".into())]);
        assert!(matches!(
            record.0.get(&Key::Str("a".into())),
            Some(Value::Members(_))
        ));
        assert_eq!(
            record.0.get(&Key::Str("b".into())),
            Some(&Value::from(Atom::from_iter([(int(2), truth.clone())])))
        );
        assert!(matches!(
            value(cx, "Nested").map_err(text)?,
            Value::Function(_)
        ));
        for (name, expected) in [
            ("Same", true),
            ("Differs", false),
            ("InSpace", true),
            ("InFunctions", true),
            ("Outside", false),
            ("OtherFields", false),
        ] {
            let Value::Bool(holds) = value(cx, name).map_err(text)? else {
                return Err(format!("{name} is not a Boolean"));
            };
            assert_eq!(cx.manager.is_true(&holds), expected, "{name}");
            assert!(
                cx.manager.is_true(&holds) || cx.manager.is_false(&holds),
                "{name}"
            );
        }
        assert!(matches!(
            value(cx, "Selected").map_err(text)?,
            Value::Members(_)
        ));
        let Value::Function(updated) = value(cx, "Updated").map_err(text)? else {
            return Err("Updated is not a function".to_owned());
        };
        let Some(Value::Function(slots)) = updated.0.get(&Key::Str("a".into())) else {
            return Err("Updated.a is not a function".to_owned());
        };
        assert_eq!(
            slots.0.get(&int(2)),
            Some(&Value::from(Atom::from_iter([(int(1), truth.clone())])))
        );
        let Some(Value::Members(b)) = updated.0.get(&Key::Str("b".into())) else {
            return Err("Updated.b is not a set".to_owned());
        };
        assert_eq!(b.items.keys().cloned().collect::<Vec<_>>(), [int(3)]);
        Ok(())
    })
}

/// A set literal of `n` distinct strings.
fn strings(n: usize) -> String {
    let mut out = String::from("{");
    for i in 0..n {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "\"s{i}\"");
    }
    out.push('}');
    out
}

/// The refusal of a record past the check's budget for large values.
fn spent() -> String {
    format!("record domain exceeds 16384 alternatives{LARGE_VALUES_SPENT}")
}

#[test]
fn a_large_record_set_draws_on_the_budget() -> Outcome<()> {
    assert_eq!(ALTERNATIVES, 16_384);
    let doc = document(&format!(
        "S128 == {}\nS129 == {}\nAtLimit == [a : S128, b : S128]\nOver == [a : S129, b : S128]\n\
         Kinds == [a : S129, b : S128, c : 1]",
        strings(128),
        strings(129)
    ))?;
    // 129 first fields, 129 * 128 second ones, and a record and its two
    // components for each of the 16512.
    let cost = 129 + 16_512 * 4;
    let limits = Limits::default().with_large_values(cost);
    with_limits(&doc, &Base, &limits, |cx| {
        match value(cx, "AtLimit").map_err(text)? {
            Value::Members(set) => assert_eq!(set.items.len(), 16_384),
            other => return Err(format!("AtLimit: {other:?}")),
        }
        assert_eq!(cx.limits.large_values_used(), 0);
        match value(cx, "Over").map_err(text)? {
            Value::Members(set) => {
                assert_eq!(set.items.len(), 16_512);
                // The last factor varies fastest, as in a small set.
                let record = |a: &str, b: &str| {
                    Key::Record(vec![
                        ("a".to_owned(), string(a)),
                        ("b".to_owned(), string(b)),
                    ])
                };
                let keys: Vec<&Key> = set.items.keys().take(129).collect();
                assert_eq!(*keys[0], record("s0", "s0"));
                assert_eq!(*keys[1], record("s0", "s1"));
                assert_eq!(*keys[128], record("s1", "s0"));
            }
            other => return Err(format!("Over: {other:?}")),
        }
        assert_eq!(cx.limits.large_values_used(), cost);
        // The budget is the whole check's, so a second set refuses.
        assert_eq!(refusal(value(cx, "Over"))?, spent());
        // The kinds are checked before the size.
        assert_eq!(
            refusal(value(cx, "Kinds"))?,
            "record fields must have finite scalar values"
        );
        Ok(())
    })?;
    let limits = Limits::default().with_large_values(cost - 1);
    with_limits(&doc, &Base, &limits, |cx| {
        assert_eq!(refusal(value(cx, "Over"))?, spent());
        Ok(())
    })
}

/// One value may not outgrow the memory estimate, whatever the budget.
#[test]
fn a_large_record_set_fits_the_memory_estimate() -> Outcome<()> {
    let doc = document(&format!("Over == [a : {0}, b : {0}]", strings(129)))?;
    // Three components of 64 bytes for each of the 16641 records.
    for (bytes, fits) in [(16_641 * 192, true), (16_641 * 192 - 1, false)] {
        let limits = Limits::default().with_memory_estimate(bytes);
        with_limits(&doc, &Base, &limits, |cx| {
            match value(cx, "Over") {
                Ok(_) => assert!(fits),
                other => {
                    assert!(!fits);
                    assert_eq!(
                        refusal(other)?,
                        "record domain exceeds the memory one value may take"
                    );
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// The memory of a value is that of all its levels, also below
/// [`ALTERNATIVES`].
#[test]
fn a_nested_value_fits_the_memory_estimate() -> Outcome<()> {
    let row = |of: &str| format!("<<{}>>", [of; 10].join(", "));
    let doc = document(&format!(
        "R1(p) == {}\nR2(p) == LET w == R1(p) IN {}\nR3(p) == LET w == R2(p) IN {}\n\
         S == {}\nT == {}\nShallow == {{R1(p) : p \\in S}} \\X T\nDeep == {{R3(p) : p \\in S}} \\X T",
        row("p"),
        row("w"),
        row("w"),
        strings(128),
        strings(126),
    ))?;
    let too_large = "tuple domain exceeds the memory one value may take";
    // A pair, a row and its ten strings, and a string, for each of the 16128.
    let shallow = 16_128 * 13 * 64;
    for (bytes, fits) in [(shallow, true), (shallow - 1, false)] {
        let limits = Limits::default().with_memory_estimate(bytes);
        with_limits(&doc, &Base, &limits, |cx| {
            match value(cx, "Shallow") {
                Ok(_) => assert!(fits),
                other => {
                    assert!(!fits);
                    assert_eq!(refusal(other)?, too_large);
                }
            }
            assert_eq!(cx.limits.large_values_used(), 0);
            Ok(())
        })?;
    }
    // The same pairs with 1111 keys in each first part pass the default.
    with_limits(&doc, &Base, &Limits::default(), |cx| {
        assert_eq!(refusal(value(cx, "Deep"))?, too_large);
        Ok(())
    })
}

/// Only the combinations some state has cost anything: false alternatives
/// are dropped before the fields are combined.
#[test]
fn a_large_record_costs_its_live_alternatives() -> Outcome<()> {
    let doc = document("Make(v, w) == [a |-> v, b |-> w]")?;
    // One combination of the first field, one of both, and one record of two
    // components.
    let limits = Limits::default().with_large_values(5);
    with_limits(&doc, &Base, &limits, |cx| {
        let falsity = cx.manager.constant(false);
        let truth = cx.manager.constant(true);
        let wide = |count: i64| -> Value {
            Atom::from_iter((0..count).map(|i| {
                let guard = if i == 0 { &truth } else { &falsity };
                (int(i), guard.clone())
            }))
            .into()
        };
        let mut env = Env::default();
        env.locals.insert(Slot(0), wide(1000));
        env.locals.insert(Slot(1), wide(1000));
        let made = eval::eval(cx, body(cx.ir, "Make")?, &env, &Assigned::new()).map_err(text)?;
        match made {
            Value::Atom(atom) => assert_eq!(atom.0.len(), 1),
            other => return Err(format!("{other:?}")),
        }
        assert_eq!(cx.limits.large_values_used(), 5);
        Ok(())
    })
}

/// An operator on a large sequence draws on the budget for each combination
/// of its operands, before it tries any.
#[test]
fn a_large_sequence_operand_costs_its_combinations() -> Outcome<()> {
    let doc = sequence_document("Join(v, w) == v \\o w\nPut(v, w) == Append(v, w)")?;
    let used = |name: &str, left: usize, right: usize| {
        with_limits(&doc, &Base, &Limits::default(), |cx| {
            let truth = cx.manager.constant(true);
            let wide = |count: usize, tuple: bool| -> Value {
                Atom::from_iter((0..count).map(|at| {
                    let item = int(i64::try_from(at).unwrap_or(i64::MAX));
                    let key = if tuple { Key::Tuple(vec![item]) } else { item };
                    (key, truth.clone())
                }))
                .into()
            };
            let mut env = Env::default();
            env.locals.insert(Slot(0), wide(left, true));
            env.locals.insert(Slot(1), wide(right, name == "Join"));
            let made = eval::eval(cx, body(cx.ir, name)?, &env, &Assigned::new());
            Ok((made.map(|_| ()), cx.limits.large_values_used()))
        })
    };
    for name in ["Join", "Put"] {
        // Each value kept past the limit costs its three components too.
        let kept = |count: usize| u64::try_from((count - ALTERNATIVES) * 3);
        let (made, small) = used(name, ALTERNATIVES, 2)?;
        made.map_err(text)?;
        assert_eq!(Ok(small), kept(2 * ALTERNATIVES), "{name}");
        let (made, large) = used(name, ALTERNATIVES + 1, 2)?;
        made.map_err(text)?;
        let tried = u64::try_from(2 * (ALTERNATIVES + 1)).map_err(|e| e.to_string())?;
        assert_eq!(Ok(large - tried), kept(2 * (ALTERNATIVES + 1)), "{name}");
        let (made, _) = used(name, ALTERNATIVES + 1, ALTERNATIVES)?;
        assert_eq!(
            refusal(made)?,
            format!("sequence operator exceeds 16384 alternatives{LARGE_VALUES_SPENT}"),
            "{name}"
        );
    }
    Ok(())
}

/// Records the string literals the evaluator reaches.
#[derive(Default)]
struct Recorder {
    seen: RefCell<Vec<String>>,
}

impl Dialect for Recorder {
    fn kind(&self) -> &'static str {
        "source"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn eval(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        _env: &Env,
        _assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        if let Expr::Str(text) = &eval::node(cx.ir, expr)?.expr {
            self.seen.borrow_mut().push(text.to_string());
        }
        Ok(None)
    }
}

fn order(defs: &str, name: &str) -> Outcome<(Vec<String>, Option<String>)> {
    let doc = document(defs)?;
    let recorder = Recorder::default();
    let outcome = with_doc(&doc, &recorder, |cx| {
        Ok(match value(cx, name) {
            Ok(_) => None,
            Err(Error::Refusal(reason)) => Some(reason),
            Err(other) => return Err(text(other)),
        })
    })?;
    Ok((recorder.seen.take(), outcome))
}

fn seen(texts: &[&str]) -> Vec<String> {
    texts.iter().map(|&text| text.to_owned()).collect()
}

#[test]
fn fields_are_evaluated_in_name_order_before_any_kind_check() -> Outcome<()> {
    let defs = r#"
Order == [c |-> "c", a |-> "a", b |-> "b"]
First == [b |-> {"b"}.x, a |-> [k |-> "a"].z]
Kinds == [a |-> {"a"}, b |-> [k |-> "b"].z]
Selected == [k |-> "r"].k
"#;
    assert_eq!(order(defs, "Order")?, (seen(&["a", "b", "c"]), None));
    // The first field in name order to refuse decides.
    assert_eq!(
        order(defs, "First")?,
        (seen(&["a"]), Some("record lacks field z".to_owned()))
    );
    // Every field is evaluated before the kinds are checked.
    assert_eq!(
        order(defs, "Kinds")?,
        (seen(&["a", "b"]), Some("record lacks field z".to_owned()))
    );
    assert_eq!(order(defs, "Selected")?, (seen(&["r"]), None));
    Ok(())
}

#[test]
fn duplicate_fields_are_refused_before_any_field_is_read() -> Outcome<()> {
    // The frontend may reject a duplicate field itself; the engine's check
    // is then reached only by a document written by hand, so write one.
    let mut doc = document(r#"Rec == [a |-> "one", b |-> "two"]"#)?;
    let rec = body(&doc.ir, "Rec")?;
    let mut json = serde_json::to_value(&*doc.ir).map_err(|error| error.to_string())?;
    let fields = json
        .pointer_mut(&format!("/exprs/{}/expr/Record", rec.index()))
        .and_then(serde_json::Value::as_array_mut)
        .ok_or("no record node")?;
    for field in fields.iter_mut() {
        if let Some(name) = field.get_mut("name") {
            *name = serde_json::Value::from("a");
        }
    }
    let ir: Ir = serde_json::from_value(json).map_err(|error| error.to_string())?;
    doc.ir = Arc::new(ir);
    let recorder = Recorder::default();
    let reason = with_doc(&doc, &recorder, |cx| refusal(value(cx, "Rec")))?;
    assert_eq!(reason, "duplicate record field");
    assert_eq!(recorder.seen.take(), Vec::<String>::new());
    Ok(())
}

#[test]
fn a_record_under_symmetry_asks_for_value_permutation() -> Outcome<()> {
    let defs = r#"Rec == [a |-> "on"]
Set == [a : {"on"}]
Sel == (1).a"#;
    let mut doc = document(defs)?;
    doc.symmetry = Some(Symmetry {
        atoms: vec!["p1".to_owned(), "p2".to_owned()],
        maps: vec![vec![1, 0]],
    });
    with_doc(&doc, &Base, |cx| {
        for name in ["Rec", "Set"] {
            assert_eq!(
                value(cx, name),
                Err(Error::NeedsValuePermutation(
                    "symmetry on record-valued finite domains".to_owned()
                )),
                "{name}"
            );
        }
        // Selection has no symmetry check.
        assert_eq!(
            refusal(value(cx, "Sel"))?,
            "field selection outside a finite record domain"
        );
        Ok(())
    })
}
