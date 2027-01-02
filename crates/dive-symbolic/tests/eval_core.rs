//! The evaluator core and the specification check.
//!
//! Each test lowers a small module and evaluates one of its definitions with
//! the base evaluator. The differential ladder compares the same code with
//! the Python engine through `assume[i]` and `spec`
//! (`conformance/symbolic-behavior/corpus/K2.toml`); these tests pin what
//! the ladder cannot see: the order in which subexpressions are evaluated,
//! every refusal of the ported range, the refusals Python only meets by
//! accident, and shapes no exporter writes.

use std::any::Any;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;

use dive_ir::BuiltinOp::{Cap, Cup, SetMinus};
use dive_ir::{Arg, DefId, Expr, ExprId, Ir, Pass, VarId};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::bind::{self, Request};
use dive_symbolic::dialect::{Base, Dialect};
use dive_symbolic::eval::{self, core};
use dive_symbolic::input::{InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::model::{Assigned, Cx, Env, Model};
use dive_symbolic::pyrepr::Key;
use dive_symbolic::value::{Atom, Enumeration, Function, Members, Value};
use dive_symbolic::{Error, Limits, spec};

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

/// A module with one state variable `x`, a constant `C`, the standard
/// `Init` and `Next`, and `defs`.
fn module(defs: &str) -> String {
    format!(
        "---- MODULE Core ----\n\
         EXTENDS Naturals\n\
         CONSTANT C\n\
         VARIABLE x\n\
         {defs}\n\
         Init == x = 0\n\
         Next == x' = x\n\
         ====\n"
    )
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
    let analysis = dive_sema::analyze_source("Core.tla", source, &dive_sema::Options::default());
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

/// Runs `test` with a context over `doc` and two state bits under `dialect`.
fn with_doc<T>(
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

/// Runs `test` over the module with `defs`.
fn with_defs<T>(defs: &str, test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>) -> Outcome<T> {
    let doc = document(lower(&module(defs))?)?;
    with_doc(&doc, &Base, &Limits::default(), test)
}

/// The value of the definition `name`, read as `ASSUME`s are: in an empty
/// environment, with nothing assigned.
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
        Err(Error::Refusal(reason) | Error::FalseAssumption { reason, .. }) => Ok(reason),
        other => Err(format!("expected a refusal: {other:?}")),
    }
}

/// The refusal of each definition, evaluated in turn.
fn refusals(defs: &str, expected: &[(&str, &str)]) -> Outcome<()> {
    with_defs(defs, |cx| {
        for (name, reason) in expected {
            assert_eq!(refusal(value(cx, name))?, *reason, "{name}");
        }
        Ok(())
    })
}

fn truth(cx: &mut Cx<'_>, name: &str) -> Outcome<bool> {
    match value(cx, name).map_err(text)? {
        Value::Bool(f) if cx.manager.is_true(&f) => Ok(true),
        Value::Bool(f) if cx.manager.is_false(&f) => Ok(false),
        other => Err(format!("{name} is not a constant Boolean: {other:?}")),
    }
}

fn atom(cx: &Cx<'_>, keys: &[Key]) -> Value {
    let truth = cx.manager.constant(true);
    Atom::from_iter(keys.iter().map(|key| (key.clone(), truth.clone()))).into()
}

fn string(text: &str) -> Key {
    Key::Str(text.to_owned())
}

#[test]
fn literals_are_ground_scalars() -> Outcome<()> {
    with_defs(
        "Seven == 7\nZeros == 007\nName == \"on\"\nYes == TRUE\nLargest == 2147483647",
        |cx| {
            assert_eq!(value(cx, "Seven").map_err(text)?, atom(cx, &[Key::Int(7)]));
            assert_eq!(value(cx, "Zeros").map_err(text)?, atom(cx, &[Key::Int(7)]));
            assert_eq!(value(cx, "Name").map_err(text)?, atom(cx, &[string("on")]));
            assert_eq!(
                value(cx, "Largest").map_err(text)?,
                atom(cx, &[Key::Int(2_147_483_647)])
            );
            assert!(truth(cx, "Yes")?);
            Ok(())
        },
    )
}

#[test]
fn base_prefixed_numerals_use_the_same_range_as_decimal_ones() -> Outcome<()> {
    with_defs("Hex == \\h1F\nOctal == \\o17\nBinary == \\b101", |cx| {
        for (name, integer) in [("Hex", 31), ("Octal", 15), ("Binary", 5)] {
            assert_eq!(
                value(cx, name).map_err(text)?,
                atom(cx, &[Key::Int(integer)])
            );
        }
        Ok(())
    })?;
    refusals(
        "Large == 2147483648\nWide == \\h80000000",
        &[
            ("Large", "integer outside the nominal TLC range"),
            ("Wide", "integer outside the nominal TLC range"),
        ],
    )
}

#[test]
fn the_core_tags_evaluate_as_in_tla() -> Outcome<()> {
    let defs = r#"
Pair(a, b) == {a, b}
Same(a, b) == a = b
Table == [p \in {"p1", "p2"} |-> p = "p1"]
Flip(f) == [f EXCEPT !["p1"] = ~@]
Status == [p \in {"p1", "p2"} |-> "idle"]
Nested == [p \in {"p1", "p2"} |-> [q \in {"p1", "p2"} |-> {q}]]
T1 == \A p \in {"p1", "p2"} : \E q \in {"p1", "p2"} : Same(p, q)
T2 == Table["p1"] /\ ~Table["p2"]
T3 == Flip(Table)["p1"] = FALSE
T4 == Status \in [{"p1", "p2"} -> {"idle", "busy"}]
T5 == Pair(1, 2) \cup {3} = {3, 2, 1}
T6 == ({1, 2} \cap {2, 3}) \ {2} = {}
T7 == {"p1"} \in SUBSET {"p1", "p2"} /\ {"p1"} \subseteq {"p1", "p2"}
T8 == IF Same(1, 1) THEN TRUE ELSE FALSE
T9 == (1 = 2) => FALSE
T10 == \A p, q \in {1, 2} : p = q \/ p /= q
T11 == ~\E p \in {1}, q \in {} : TRUE
T12 == [Nested EXCEPT !["p1"]["p2"] = @ \cup {"p1"}]["p1"]["p2"] = {"p1", "p2"}
T13 == 3 \notin {1, 2}
T14 == {TRUE, FALSE} = {FALSE, TRUE}
T15 == [Status EXCEPT !["p2"] = "busy"] /= Status
T16 == BOOLEAN = {FALSE, TRUE} /\ TRUE \in BOOLEAN
T17 == \A b \in BOOLEAN : b \/ ~b
T18 == {b \in BOOLEAN : b} = {TRUE}
T19 == Table \in [{"p1", "p2"} -> BOOLEAN]
T20 == \E s \in SUBSET {1, 2} : s = {2}
T21 == \A s \in SUBSET ({1, 2} \X {"a"}) : s \subseteq {1, 2} \X {"a"}
T22 == {s \in SUBSET {1, 2, 3} : 2 \in s} = {{2}, {1, 2}, {2, 3}, {1, 2, 3}}
T23 == ~\E s \in SUBSET {} : s /= {}
F1 == \E p \in {1, 2} : p = 3
F2 == \A p \in {1, 2} : p = 1
F3 == {1} \subseteq {}
"#;
    with_defs(defs, |cx| {
        for index in 1..=23 {
            assert!(truth(cx, &format!("T{index}"))?, "T{index}");
        }
        for index in 1..=3 {
            assert!(!truth(cx, &format!("F{index}"))?, "F{index}");
        }
        Ok(())
    })
}

/// Several `EXCEPT` clauses apply in order, each `@` reading the result of
/// the clauses before it, as `[[f EXCEPT !p = a] EXCEPT !q = b]` does.
#[test]
fn except_clauses_apply_in_order() -> Outcome<()> {
    let defs = r"
Zero == [p \in {1, 2} |-> 0]
Sets == [p \in {1} |-> {1}]
Both == [Zero EXCEPT ![1] = 1, ![2] = 1] = [p \in {1, 2} |-> 1]
Chained == [Sets EXCEPT ![1] = @ \cup {2}, ![1] = @ \cup {3}][1] = {1, 2, 3}
Later == [Zero EXCEPT ![1] = 1, ![1] = 2][1] = 2
Outside == [Zero EXCEPT ![1] = 1, ![3] = 1] = [Zero EXCEPT ![1] = 1]
";
    with_defs(defs, |cx| {
        // An index outside the domain leaves the function as it is, as Core
        // and TLC give.
        for name in ["Both", "Chained", "Later", "Outside"] {
            assert!(truth(cx, name)?, "{name}");
        }
        Ok(())
    })
}

/// A tuple is a scalar keyed by its components, `\X` is the set of them
/// and `t[i]` selects a component.
#[test]
fn tuples_are_scalars() -> Outcome<()> {
    let defs = r#"
Pair == <<1, "a">>
T1 == Pair \in {1, 2} \X {"a"}
T2 == <<1, 2>>[2] = 2
T3 == \E t \in {1, 2} \X {3} : t[1] = 2
T4 == <<1, 2>> /= <<2, 1>>
T5 == <<>> = <<>>
T6 == <<TRUE, 1>> = <<1 = 1, 1>>
T7 == ({1, 2} \X {1, 2}) \ {<<1, 1>>, <<2, 2>>} = {<<2, 1>>, <<1, 2>>}
T8 == \A t \in {1} \X {2} \X {3} : t[1] + t[2] = t[3]
T9 == <<1>> = [i \in {1} |-> 1]
Component == <<{1}>>
T10 == Component[1] = {1}
T11 == Component = [i \in {1} |-> {1}]
F1 == <<1, 2>> = <<2, 1>>
F2 == <<1>> \in {<<2>>}
F3 == \E t \in {1, 2} \X {3} : t[2] = 1
F4 == <<1>> = [i \in {2} |-> 1]
F5 == Component = [i \in {0} |-> {1}]
"#;
    with_defs(defs, |cx| {
        for index in 1..=11 {
            assert!(truth(cx, &format!("T{index}"))?, "T{index}");
        }
        for index in 1..=5 {
            assert!(!truth(cx, &format!("F{index}"))?, "F{index}");
        }
        let pair = Key::Tuple(vec![Key::Int(1), string("a")]);
        assert_eq!(value(cx, "Pair").map_err(text)?, atom(cx, &[pair]));
        Ok(())
    })?;
    refusals(
        r"
Component == <<[i \in {2} |-> {1}]>>
Position == <<1, 2>>[3]
Scalar == 1[1]
Factor == {1} \X 1
Function == <<1>> = [i \in {TRUE} |-> 1]
",
        &[
            (
                "Component",
                "tuple components must have finite scalar values",
            ),
            ("Position", "index outside finite function domain"),
            ("Scalar", "function application"),
            ("Factor", "Cartesian product of a non-set"),
            ("Function", "mixed-type equality"),
        ],
    )
}

/// Each `EXCEPT` clause applies to the result of the ones before it, and
/// `!.f` replaces a record field.
#[test]
fn except_clauses_apply_in_turn() -> Outcome<()> {
    let defs = r"
Zero == [p \in {1, 2} |-> 0]
T1 == [Zero EXCEPT ![1] = 1, ![2] = 2] = [p \in {1, 2} |-> p]
T2 == [Zero EXCEPT ![1] = @ + 1, ![1] = @ + 1][1] = 2
T3 == [[a |-> 1, b |-> 2] EXCEPT !.a = @ + 1, !.b = 0] = [a |-> 2, b |-> 0]
T4 == [[p \in {1} |-> [a |-> 1]] EXCEPT ![1].a = 5][1].a = 5
T5 == \A r \in [a : {1, 2}, b : {3}] : [r EXCEPT !.a = 3 - @].a = 3 - r.a
T6 == [[a |-> 1, b |-> 2] EXCEPT !.a = 1] = [a |-> 1, b |-> 2]
T7 == [Zero EXCEPT ![1] = 1, ![3] = 2] = [Zero EXCEPT ![1] = 1]
T8 == [[a |-> 1] EXCEPT !.b = 2] = [a |-> 1]
F1 == [Zero EXCEPT ![1] = 1, ![1] = 0] = [Zero EXCEPT ![1] = 1]
";
    with_defs(defs, |cx| {
        for index in 1..=8 {
            assert!(truth(cx, &format!("T{index}"))?, "T{index}");
        }
        assert!(!truth(cx, "F1")?, "F1");
        Ok(())
    })?;
    refusals(
        r"
Zero == [p \in {1, 2} |-> 0]
Scalar == [1 EXCEPT ![1] = 2]
",
        &[("Scalar", "EXCEPT through a nonfunction")],
    )
}

/// `!.f` replaces a record field, for each record alternative.
#[test]
fn except_replaces_record_fields() -> Outcome<()> {
    let defs = r"
T1 == [[a |-> 1, b |-> 2] EXCEPT !.a = @ + 1, !.b = 0] = [a |-> 2, b |-> 0]
T2 == [[p \in {1} |-> [a |-> 1]] EXCEPT ![1].a = 5][1].a = 5
T3 == \A r \in [a : {1, 2}, b : {3}] : [r EXCEPT !.a = 3 - @].a = 3 - r.a
T4 == [[a |-> 1, b |-> 2] EXCEPT !.a = 1] = [a |-> 1, b |-> 2]
T5 == [[a |-> 1] EXCEPT !.b = 2] = [a |-> 1]
";
    with_defs(defs, |cx| {
        for index in 1..=5 {
            assert!(truth(cx, &format!("T{index}"))?, "T{index}");
        }
        Ok(())
    })?;
    refusals(
        r"
Scalar == [1 EXCEPT ![1] = 2]
",
        &[("Scalar", "EXCEPT through a nonfunction")],
    )
}

/// The `Sequences` operators on tuples. A partial operator refuses when an
/// alternative it cannot apply to is live.
#[test]
fn sequence_operators_work_on_tuples() -> Outcome<()> {
    let source = module(
        r"
Odd(v) == v % 2 = 1
T1 == Append(<<1>>, 2) = <<1, 2>>
T2 == Len(<<1, 2>>) = 2 /\ Len(<<>>) = 0
T3 == Head(<<3, 4>>) = 3 /\ Tail(<<3, 4>>) = <<4>>
T4 == <<1>> \o <<2>> = <<1, 2>>
T5 == SubSeq(<<1, 2, 3>>, 2, 3) = <<2, 3>> /\ SubSeq(<<1>>, 3, 2) = <<>>
T6 == SelectSeq(<<1, 2, 3>>, Odd) = <<1, 3>>
T7 == \A s \in {<<1>>, <<1, 2>>} : Head(s) = 1
Empty == Head(<<>>)
Rest == Tail(<<>>)
Outside == SubSeq(<<1>>, 1, 3)
Scalar == Len(1)
",
    )
    .replace("EXTENDS Naturals", "EXTENDS Naturals, Sequences");
    let doc = document(lower(&source)?)?;
    with_doc(&doc, &Base, &Limits::default(), |cx| {
        for index in 1..=7 {
            assert!(truth(cx, &format!("T{index}"))?, "T{index}");
        }
        for (name, reason) in [
            ("Empty", "SequencesHead of the empty sequence"),
            ("Rest", "SequencesTail of the empty sequence"),
            ("Outside", "SubSeq index outside the sequence"),
            ("Scalar", "sequence operand for SequencesLen"),
        ] {
            assert_eq!(refusal(value(cx, name))?, reason, "{name}");
        }
        Ok(())
    })
}

#[test]
fn functions_sets_and_spaces_keep_python_order() -> Outcome<()> {
    let defs = r#"
Fcn == [p \in {"b", "a"} |-> p = "a"]
Set == {3, 1, 3, 2}
Space == [{1} -> {2}]
Powerset == SUBSET {1}
"#;
    with_defs(defs, |cx| {
        let truth = cx.manager.constant(true);
        let falsity = cx.manager.constant(false);
        let Value::Function(fcn) = value(cx, "Fcn").map_err(text)? else {
            return Err("Fcn is not a function".to_owned());
        };
        assert_eq!(
            fcn.0.keys().collect::<Vec<_>>(),
            [&string("b"), &string("a")]
        );
        assert_eq!(fcn.0.get(&string("a")), Some(&Value::Bool(truth.clone())));
        assert_eq!(fcn.0.get(&string("b")), Some(&Value::Bool(falsity)));
        let Value::Members(set) = value(cx, "Set").map_err(text)? else {
            return Err("Set is not a set".to_owned());
        };
        assert_eq!(
            set.items.keys().collect::<Vec<_>>(),
            [&Key::Int(3), &Key::Int(1), &Key::Int(2)]
        );
        assert_eq!(set.enumeration, Enumeration::Reducible);
        assert!(matches!(
            value(cx, "Space").map_err(text)?,
            Value::FunctionSpace(_)
        ));
        assert!(matches!(
            value(cx, "Powerset").map_err(text)?,
            Value::PowerSet(_)
        ));
        Ok(())
    })
}

/// A dialect that records the literal of every expression it is asked to
/// evaluate, then leaves the evaluation to the base.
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
        if let Expr::Num(text) | Expr::Str(text) = &eval::node(cx.ir, expr)?.expr {
            self.seen.borrow_mut().push(text.to_string());
        }
        Ok(None)
    }
}

/// The literals evaluated for `name`, in order, and its refusal if any.
fn order(defs: &str, name: &str) -> Outcome<(Vec<String>, Option<String>)> {
    let doc = document(lower(&module(defs))?)?;
    let recorder = Recorder::default();
    let outcome = with_doc(&doc, &recorder, &Limits::default(), |cx| {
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
fn arguments_are_evaluated_left_to_right_before_the_body() -> Outcome<()> {
    let defs = r#"
Three(a, b, c) == {c, "body"}
Call == Three("a", "b", "c")
Refused == Three("a", {[p \in {0} |-> "b"]}, "c")
Unread == Three((CHOOSE k : TRUE), "b", "c")
Read == Three("a", "b", (CHOOSE k : TRUE))
"#;
    assert_eq!(order(defs, "Call")?, (seen(&["a", "b", "c", "body"]), None));
    // The first argument to refuse decides; the ones after it are not read.
    assert_eq!(
        order(defs, "Refused")?,
        (seen(&["a", "0", "b"]), Some("set of nonscalars".to_owned()))
    );
    // An unbounded CHOOSE is refused where the body reads it, as in TLC.
    assert_eq!(order(defs, "Unread")?, (seen(&["b", "c", "body"]), None));
    assert_eq!(
        order(defs, "Read")?,
        (seen(&["a", "b"]), Some("unbounded CHOOSE".to_owned()))
    );
    Ok(())
}

#[test]
fn operands_are_evaluated_in_python_order() -> Outcome<()> {
    let defs = r#"
Equal == "l" = "r"
Member == "m" \in {"s"}
Apply == [k \in {"d"} |-> "v"]["i"]
Except == [[k \in {"d"} |-> "v"] EXCEPT !["d"] = "n"]
Both == FALSE /\ ("a" = "b") /\ ("c" = "d")
Either == TRUE \/ ("a" = "b")
Implies == ("a" = "b") => ("c" = "d")
Constant == IF TRUE THEN "then" ELSE "else"
Quant == \A k \in {"a", "b"} : "x" = "y"
Exists == \E k \in {"a"}, j \in {"b", "c"} : "x" = "y"
Space == [{"d"} -> {"r"}]
SetOp == {"l"} \cup {"r"}
"#;
    let cases: &[(&str, &[&str], Option<&str>)] = &[
        ("Equal", &["l", "r"], None),
        ("Member", &["m", "s"], None),
        // The function is read before the argument, and the argument before
        // the domain is checked.
        (
            "Apply",
            &["d", "v", "i"],
            Some("index outside finite function domain"),
        ),
        ("Except", &["d", "v", "d", "n"], None),
        // Every item of a junction is read, whatever the ones before it are.
        ("Both", &["a", "b", "c", "d"], None),
        ("Either", &["a", "b"], None),
        ("Implies", &["a", "b", "c", "d"], None),
        // A constant condition reads one branch.
        ("Constant", &["then"], None),
        // Domains first, then the body under every binding.
        ("Quant", &["a", "b", "x", "y", "x", "y"], None),
        ("Exists", &["a", "b", "c", "x", "y", "x", "y"], None),
        ("Space", &["d", "r"], None),
        ("SetOp", &["l", "r"], None),
    ];
    for (name, expected, refused) in cases {
        assert_eq!(
            order(defs, name)?,
            (seen(expected), refused.map(str::to_owned)),
            "{name}"
        );
    }
    Ok(())
}

#[test]
fn a_binder_enumerates_with_the_last_variable_fastest() -> Outcome<()> {
    let defs = r#"
Cells == [p \in {"a", "b"} |-> [q \in {1, 2} |-> <<p, q>>]]
Order == \A p \in {"a", "b"}, q \in {1, 2} : {p} = {q}
"#;
    let doc = document(lower(&module(defs))?)?;
    let recorder = Recorder::default();
    with_doc(&doc, &recorder, &Limits::default(), |cx| {
        let expr = body(cx.ir, "Order")?;
        let quant = eval::node(cx.ir, expr).map_err(text)?.expr.clone();
        let Expr::Quant { bounds, .. } = quant else {
            return Err("Order is not a quantifier".to_owned());
        };
        let binder = dive_symbolic::dialect::Binder {
            bounds: &bounds,
            multiple: true,
            known_domains: None,
            by_value: false,
        };
        let mut keys = Vec::new();
        core::bindings(
            cx,
            &binder,
            &Env::default(),
            &Assigned::new(),
            &mut |cx, bound, guard, scope| {
                assert!(cx.manager.is_true(&guard));
                assert_eq!(scope.locals.len(), 2);
                keys.push(bound.to_vec());
                Ok(())
            },
        )
        .map_err(text)?;
        assert_eq!(
            keys,
            [
                vec![string("a"), Key::Int(1)],
                vec![string("a"), Key::Int(2)],
                vec![string("b"), Key::Int(1)],
                vec![string("b"), Key::Int(2)],
            ]
        );
        Ok(())
    })
}

#[test]
fn calls_are_refused_outside_top_level_definitions() -> Outcome<()> {
    let defs = r"
Id(v) == v
Twice(F(_), v) == F(F(v))
One == TRUE
Argument == Twice(Id, TRUE)
Pair(F(_, _)) == F({1}, {2})
Builtin == Pair(\cup)
";
    with_defs(defs, |cx| {
        // A user definition passed as an operator argument is called by
        // name; a built-in one is refused.
        assert!(truth(cx, "Argument")?);
        assert_eq!(refusal(value(cx, "Builtin"))?, "operator argument");
        // The body of Twice applies its parameter, unbound in an empty frame.
        let twice = body(cx.ir, "Twice")?;
        let mut env = Env::default();
        let truth = cx.manager.constant(true);
        env.locals.insert(dive_ir::Slot(1), Value::Bool(truth));
        assert_eq!(
            refusal(eval::eval(cx, twice, &env, &Assigned::new()))?,
            "unbound operator parameter"
        );
        // A standard operator's definition, called directly.
        let plus = cx
            .ir
            .defs()
            .iter()
            .position(|def| def.std.is_some())
            .ok_or("no standard operator")?;
        let plus = DefId(u32::try_from(plus).map_err(|error| error.to_string())?);
        let name = cx.ir.def(plus).name.clone();
        assert_eq!(
            refusal(core::call(cx, plus, &[], &Env::default(), &Assigned::new()))?,
            format!("local, instantiated, recursive or standard operator: {name}")
        );
        // Arity, which SANY already checks.
        let id = cx.ir.root_def("Id").ok_or("no Id")?;
        assert_eq!(
            refusal(core::call(cx, id, &[], &Env::default(), &Assigned::new()))?,
            "operator arity"
        );
        // A definition the configuration replaces, applied with arguments.
        let replaced = atom(cx, &[Key::Int(1)]);
        cx.model.overrides.insert(id, replaced);
        let one = body(cx.ir, "One")?;
        let args = [Arg::Expr {
            expr: one,
            pass: Pass::Direct,
        }];
        assert_eq!(
            refusal(core::call(cx, id, &args, &Env::default(), &Assigned::new()))?,
            "operator or layout body replaced by a value"
        );
        Ok(())
    })
}

#[test]
fn an_overridden_definition_is_its_configured_value() -> Outcome<()> {
    with_defs("Replaced == {7}\nUse == Replaced", |cx| {
        let def = cx.ir.root_def("Replaced").ok_or("no Replaced")?;
        let configured = atom(cx, &[string("v")]);
        cx.model.overrides.insert(def, configured.clone());
        let read = value(cx, "Use").map_err(text)?;
        assert!(read.is(&configured));
        Ok(())
    })
}

#[test]
fn binders_are_refused_as_in_python() -> Outcome<()> {
    refusals(
        r"
Unbounded == \A k : TRUE
Tuple == \A <<a, b>> \in {1} : TRUE
Powerset == \A s \in SUBSET (0..12) : TRUE
Many == \A a, b, c, d, e, f, g \in {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : TRUE
Empty == \A a, b, c, d, e, f \in {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} \cap {} : FALSE
Choose == CHOOSE k : TRUE
",
        &[
            ("Unbounded", "unbounded binder"),
            ("Tuple", "tuple binder arity differs from domain element"),
            ("Powerset", "powerset binder exceeds 4096 subsets"),
            (
                "Many",
                "quantifier exceeds 100000 bindings and the budget for larger values",
            ),
            ("Choose", "unbounded CHOOSE"),
        ],
    )?;
    // Python's product is exact: an empty domain admits any other.
    with_defs(
        r"Empty == \A a, b, c, d, e, f \in {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, z \in {} : FALSE",
        |cx| {
            assert!(!truth(cx, "Empty").is_err_and(|error| error.contains("exceeds")));
            Ok(())
        },
    )
}

#[test]
fn values_outside_the_fragment_are_refused() -> Outcome<()> {
    refusals(
        r#"
Application == {1}[1]
Index == [p \in {1} |-> TRUE][2]
Symbolic == [p \in {1} |-> TRUE][[q \in {1} |-> 1]]
Nonscalars == {[p \in {0} |-> 1]}
Through == [[p \in {1} |-> 1] EXCEPT ![1][2] = 2]
Unary == UNION {1}
NotAFunction == DOMAIN 1
SetKind == {1} \cup [p \in {1} |-> 1]
Mixed == {1, "one"}
NoArm == CASE FALSE -> TRUE
"#,
        &[
            ("Application", "function application"),
            ("Index", "index outside finite function domain"),
            ("Symbolic", "index outside finite function domain"),
            ("Nonscalars", "set of nonscalars"),
            ("Through", "EXCEPT through a nonfunction"),
            ("Unary", "UNION of a value that is not a set of finite sets"),
            ("NotAFunction", "DOMAIN of a value that is not a function"),
            ("SetKind", "set operation kind"),
            ("Mixed", "incomparable finite values"),
            ("NoArm", "CASE with no conditions true"),
        ],
    )
}

/// The first true guard wins, no later guard is read, `OTHER` covers the rest
/// and a label is its body.
#[test]
fn a_case_takes_its_first_true_arm() -> Outcome<()> {
    with_defs(
        r"
First == CASE FALSE -> FALSE [] TRUE -> TRUE [] TRUE -> FALSE
Unread == CASE TRUE -> TRUE [] {1}[1] -> FALSE
Fallback == CASE FALSE -> FALSE [] OTHER -> TRUE
Labeled == L:: TRUE
",
        |cx| {
            for name in ["First", "Unread", "Fallback", "Labeled"] {
                assert!(truth(cx, name)?, "{name}");
            }
            Ok(())
        },
    )
}

/// A `RECURSIVE` operator unrolls while its base case can fail.
#[test]
fn a_recursive_operator_over_a_finite_set_ends() -> Outcome<()> {
    with_defs(
        r"
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \in S : TRUE IN e + Sum(S \ {e})
Six == Sum({1, 2, 3}) = 6
",
        |cx| {
            assert!(truth(cx, "Six")?);
            Ok(())
        },
    )
}

/// No exporter writes a binary builtin outside `=` .. `\`; the IR can.
#[test]
fn a_builtin_outside_the_fragment_is_refused() -> Outcome<()> {
    let ir = lower(&module("Equal == {1} = {1}"))?;
    let equal = body(&ir, "Equal")?;
    let mut json = serde_json::to_value(&*ir).map_err(|error| error.to_string())?;
    let op = json
        .pointer_mut(&format!("/exprs/{}/expr/Builtin/op", equal.0))
        .ok_or("no builtin node")?;
    *op = serde_json::json!("Times");
    let ir: Ir = serde_json::from_value(json).map_err(|error| error.to_string())?;
    let doc = document(Arc::new(ir))?;
    with_doc(&doc, &Base, &Limits::default(), |cx| {
        assert_eq!(refusal(value(cx, "Equal"))?, "IR builtin Times");
        Ok(())
    })
}

#[test]
fn state_reads_follow_the_phase() -> Outcome<()> {
    with_defs("Now == x\nAfter == x'", |cx| {
        let unbound = "unbound state read in Init or layout: x";
        assert_eq!(refusal(value(cx, "Now"))?, unbound);
        // While Init is read, an assigned variable reads only unprimed.
        let mut assigned = Assigned::new();
        let one = atom(cx, &[Key::Int(1)]);
        assigned.insert(VarId(0), one.clone());
        let now = body(cx.ir, "Now")?;
        let after = body(cx.ir, "After")?;
        let read = eval::eval(cx, now, &Env::default(), &assigned).map_err(text)?;
        assert!(read.is(&one));
        assert_eq!(
            refusal(eval::eval(cx, after, &Env::default(), &assigned))?,
            unbound
        );
        // Afterwards, primed reads come from the branch and unprimed ones from
        // the layout.
        cx.model.reading_init = false;
        let read = eval::eval(cx, after, &Env::default(), &assigned).map_err(text)?;
        assert!(read.is(&one));
        assert_eq!(
            refusal(value(cx, "After"))?,
            "primed state read before assignment: x"
        );
        assert_eq!(
            refusal(value(cx, "Now"))?,
            "state read outside the layout: x"
        );
        let two = atom(cx, &[Key::Int(2)]);
        cx.model.state.insert(VarId(0), two.clone());
        assert!(value(cx, "Now").map_err(text)?.is(&two));
        Ok(())
    })
}

#[test]
fn only_initial_intervals_of_positions_are_sequences() -> Outcome<()> {
    with_defs("Table == [p \\in x |-> 1]", |cx| {
        cx.model.reading_init = false;
        let bit = cx.manager.current(Bit(0)).map_err(text)?;
        let truth = cx.manager.constant(true);
        let domain = Members::new(
            [(Key::Int(1), truth.clone()), (Key::Int(2), bit.clone())],
            Enumeration::Unproved,
        );
        cx.model.state.insert(VarId(0), domain.into());
        let Value::Sequence(table) = value(cx, "Table").map_err(text)? else {
            return Err("expected a sequence over the selected positions".to_owned());
        };
        let short = cx.manager.not(&bit).map_err(text)?;
        assert_eq!(
            table.len,
            Atom::from_iter([(Key::Int(1), short), (Key::Int(2), bit.clone())])
        );
        assert_eq!(table.slots, vec![atom(cx, &[Key::Int(1)]); 2]);

        // Keep both a permanently missing index and one absent in just one state.
        for domain in [
            [(Key::Int(1), truth.clone()), (Key::Int(3), bit.clone())],
            [(Key::Int(1), bit.clone()), (Key::Int(2), truth)],
        ] {
            cx.model.state.insert(
                VarId(0),
                Members::new(domain.clone(), Enumeration::Unproved).into(),
            );
            let Value::Sparse(map) = value(cx, "Table").map_err(text)? else {
                return Err("expected sparse positions".to_owned());
            };
            assert_eq!(map.0.len(), domain.len());
            for (index, present) in domain {
                assert_eq!(
                    map.0.get(&index),
                    Some(&(present, atom(cx, &[Key::Int(1)])))
                );
            }
        }
        let absent = cx.manager.constant(false);
        let only_one = Members::new(
            [
                (Key::Int(1), cx.manager.constant(true)),
                (Key::Padding(0), absent.clone()),
                (Key::Bool(true), absent),
            ],
            Enumeration::Unproved,
        );
        cx.model.state.insert(VarId(0), only_one.into());
        let Value::Function(fixed) = value(cx, "Table").map_err(text)? else {
            return Err("expected a function with just key 1".to_owned());
        };
        assert_eq!(fixed.0.len(), 1);
        assert_eq!(fixed.0.get(&Key::Int(1)), Some(&atom(cx, &[Key::Int(1)])));
        // Without a layout excluding this code it cannot be discarded.
        let other = Members::new([(Key::Padding(3), bit.clone())], Enumeration::Unproved);
        cx.model.state.insert(VarId(0), other.into());
        assert_eq!(refusal(value(cx, "Table"))?, "symbolic function domain");
        // Another kind of key is absent in the other states too.
        let other = Members::new([(Key::Bool(true), bit.clone())], Enumeration::Unproved);
        cx.model.state.insert(VarId(0), other.into());
        let Value::Sparse(map) = value(cx, "Table").map_err(text)? else {
            return Err("expected an optional entry".to_owned());
        };
        assert_eq!(map.0.len(), 1);
        assert_eq!(
            map.0.get(&Key::Bool(true)),
            Some(&(bit, atom(cx, &[Key::Int(1)])))
        );
        Ok(())
    })
}

#[test]
fn locals_constants_and_at_are_read_from_their_scope() -> Outcome<()> {
    let defs = r"
Id(v) == v
Outer == \A z \in {1} : LET g(y) == z IN g(1)
At == [[p \in {1} |-> 1] EXCEPT ![1] = @]
Read == C
";
    with_defs(defs, |cx| {
        // `v` without its frame: Python's KeyError.
        let id = body(cx.ir, "Id")?;
        assert_eq!(
            refusal(eval::eval(cx, id, &Env::default(), &Assigned::new()))?,
            "unbound local"
        );
        // `z` inside `g` is a slot of the enclosing frame.
        let g = cx
            .ir
            .defs()
            .iter()
            .find(|def| def.name == "g")
            .map(|def| def.body)
            .ok_or("no g")?;
        assert_eq!(
            refusal(eval::eval(cx, g, &Env::default(), &Assigned::new()))?,
            "captured local"
        );
        // `@` outside its update.
        let at = cx
            .ir
            .nodes()
            .iter()
            .position(|node| matches!(node.expr, Expr::ExceptAt))
            .ok_or("no @")?;
        let at = ExprId(u32::try_from(at).map_err(|error| error.to_string())?);
        assert_eq!(
            refusal(eval::eval(cx, at, &Env::default(), &Assigned::new()))?,
            "@ outside the frame of its EXCEPT update"
        );
        let mut env = Env::default();
        let one = atom(cx, &[Key::Int(1)]);
        env.set_at(one.clone(), 1, false);
        assert!(
            eval::eval(cx, at, &env, &Assigned::new())
                .map_err(text)?
                .is(&one)
        );
        // A constant an orbit proof leaves unassigned, read by the base.
        cx.model.constants = vec![None];
        assert_eq!(refusal(value(cx, "Read"))?, "unbound constant");
        cx.model.constants = vec![Some(one.clone())];
        assert!(value(cx, "Read").map_err(text)?.is(&one));
        Ok(())
    })
}

#[test]
fn an_except_replaces_one_member_and_keeps_the_order() -> Outcome<()> {
    with_defs(
        r#"Table == [[p \in {"b", "a"} |-> 1] EXCEPT !["b"] = 2]"#,
        |cx| {
            let one = atom(cx, &[Key::Int(1)]);
            let two = atom(cx, &[Key::Int(2)]);
            let expected: Value =
                Function::from_iter([(string("b"), two), (string("a"), one)]).into();
            assert_eq!(value(cx, "Table").map_err(text)?, expected);
            Ok(())
        },
    )
}

#[test]
fn set_operations_certify_their_enumeration_while_init_is_read() -> Outcome<()> {
    let defs = r"
Cup == {1} \cup {2}
Cap == {1} \cap {2}
Minus == {1} \ {2}
";
    with_defs(defs, |cx| {
        let enumeration = |cx: &mut Cx<'_>, name: &str| match value(cx, name) {
            Ok(Value::Members(set)) => Ok(set.enumeration),
            other => Err(format!("{name}: {other:?}")),
        };
        for name in ["Cup", "Cap", "Minus"] {
            assert_eq!(enumeration(cx, name)?, Enumeration::Reducible, "{name}");
        }
        cx.model.reading_init = false;
        for name in ["Cup", "Cap", "Minus"] {
            assert_eq!(enumeration(cx, name)?, Enumeration::Unproved, "{name}");
        }
        // The table of `set_enumeration` beyond two literals.
        let truth = cx.manager.constant(true);
        let bit = cx.manager.current(Bit(0)).map_err(text)?;
        let not_bit = cx.manager.not(&bit).map_err(text)?;
        let set = |items: Vec<(Key, dive_symbolic::bdd::Bdd)>, enumeration| {
            Members::new(items, enumeration)
        };
        let unique = set(vec![(Key::Int(1), truth.clone())], Enumeration::Unique);
        let other = set(vec![(Key::Int(2), truth.clone())], Enumeration::Unique);
        let overlap = set(vec![(Key::Int(1), truth.clone())], Enumeration::Unique);
        let disjoint_then = set(vec![(Key::Int(1), bit)], Enumeration::Unique);
        let disjoint_else = set(vec![(Key::Int(1), not_bit)], Enumeration::Unique);
        let unproved = set(vec![(Key::Int(3), truth.clone())], Enumeration::Unproved);
        let reducible = set(vec![(Key::Int(4), truth)], Enumeration::Reducible);
        let cases = [
            (Cup, &unique, &other, Enumeration::Unique),
            (Cup, &unique, &overlap, Enumeration::Unproved),
            (Cup, &disjoint_then, &disjoint_else, Enumeration::Unique),
            (Cup, &unique, &unproved, Enumeration::Unproved),
            (Cup, &reducible, &unique, Enumeration::Unique),
            (Cup, &reducible, &reducible, Enumeration::Reducible),
            (Cap, &unproved, &reducible, Enumeration::Reducible),
            (Cap, &unproved, &unique, Enumeration::Unproved),
            (SetMinus, &unique, &reducible, Enumeration::Unique),
            (SetMinus, &reducible, &unproved, Enumeration::Reducible),
        ];
        for (op, left, right, expected) in cases {
            assert_eq!(
                core::set_enumeration(cx, op, left, right).map_err(text)?,
                expected,
                "{op:?}"
            );
        }
        Ok(())
    })
}

#[test]
fn nesting_past_the_depth_limit_is_refused() -> Outcome<()> {
    let doc = document(lower(&module("Deep == ~~~~~~~~TRUE"))?)?;
    with_doc(&doc, &Base, &Limits::default().with_depth_limit(4), |cx| {
        assert_eq!(
            refusal(value(cx, "Deep"))?,
            "expression nesting exceeds the depth limit"
        );
        Ok(())
    })
}

/// The differences `fixtures/declared/K2.toml` declares from the Python engine.
const DECLARED: &str = include_str!("fixtures/declared/K2.toml");

fn declared(id: &str) -> Outcome<()> {
    if DECLARED.contains(&format!("id = \"{id}\"")) {
        Ok(())
    } else {
        Err(format!("fixtures/declared/K2.toml does not declare {id}"))
    }
}

/// Declared difference `long-numeral`: Python's `int` refuses a decimal
/// string over 4300 digits; Rust reads its exact value.
#[test]
fn a_numeral_over_4300_digits_has_its_exact_value() -> Outcome<()> {
    declared("long-numeral")?;
    let padded = format!("{}1", "0".repeat(4300));
    let large = format!("1{}", "0".repeat(4300));
    with_defs(
        &format!("Padded == {padded}\nLarge == {large}\nHolds == {padded} = 1"),
        |cx| {
            assert_eq!(value(cx, "Padded").map_err(text)?, atom(cx, &[Key::Int(1)]));
            assert!(truth(cx, "Holds")?);
            assert_eq!(
                refusal(value(cx, "Large"))?,
                "integer outside the nominal TLC range"
            );
            Ok(())
        },
    )
}

/// `n` definitions `Q0 .. Q<n>`, each nesting `level` (with `{}` for the
/// next one) around the next, and `Q<n> == TRUE`.
fn chain(n: usize, level: &str) -> String {
    let mut defs = format!("Q{n} == TRUE\n");
    for index in (0..n).rev() {
        let next = format!("Q{}", index + 1);
        let _ = writeln!(defs, "Q{index} == {}", level.replace("{}", &next));
    }
    defs
}

/// The tag mixes with the largest stack frames per nesting level, and the
/// plain definition and call chains.
const LEVELS: &[&str] = &[
    "{}",
    "~{}",
    "{} = TRUE",
    "{} /\\ TRUE",
    "IF TRUE THEN {} ELSE FALSE",
    "\\A v \\in {1} : {}",
    "[w \\in {1} |-> {}][1]",
    "[[w \\in {1} |-> FALSE] EXCEPT ![1] = {}][1]",
];

/// Declared difference `deep-nesting`: every chain past the limit is refused
/// by name, with the full depth on the stack and no overflow. Run in debug
/// and release builds.
#[test]
fn chains_past_the_depth_limit_are_refused_without_overflow() -> Outcome<()> {
    declared("deep-nesting")?;
    let limit = Limits::default().depth_limit;
    assert!(
        limit >= 2000,
        "the limit is below what the probe's Python accepts"
    );
    let mut cases: Vec<String> = LEVELS.iter().map(|level| chain(limit + 8, level)).collect();
    // A call chain: `Q0 == F1(TRUE)`, `F<i>(a) == F<i+1>(a)`.
    let mut calls = format!("F{}(a) == a\n", limit + 8);
    for index in (1..limit + 8).rev() {
        let _ = writeln!(calls, "F{index}(a) == F{}(a)", index + 1);
    }
    calls.push_str("Q0 == F1(TRUE)\n");
    cases.push(calls);
    dive_symbolic::limits::on_engine_stack(move || {
        for defs in &cases {
            with_defs(defs, |cx| {
                assert_eq!(
                    refusal(value(cx, "Q0"))?,
                    "expression nesting exceeds the depth limit"
                );
                Ok(())
            })?;
        }
        Ok(())
    })
    .map_err(text)?
}

/// A caller that evaluates on its own small stack gets a named refusal,
/// never an overflow: every mix past the limit on a 2 MiB thread, the
/// default for a spawned Rust thread.
#[test]
fn a_small_caller_stack_refuses_instead_of_overflowing() -> Outcome<()> {
    let limit = Limits::default().depth_limit;
    let cases: Vec<String> = LEVELS.iter().map(|level| chain(limit + 8, level)).collect();
    let caller = std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || -> Outcome<Vec<String>> {
            let mut reasons = Vec::new();
            for defs in &cases {
                reasons.push(with_defs(defs, |cx| refusal(value(cx, "Q0")))?);
            }
            Ok(reasons)
        })
        .map_err(|error| error.to_string())?;
    let reasons = caller.join().map_err(|_| "the caller thread panicked")??;
    for (level, reason) in LEVELS.iter().zip(&reasons) {
        assert!(
            reason == dive_symbolic::limits::CALLER_STACK_REFUSAL
                || reason == "expression nesting exceeds the depth limit",
            "{level}: {reason}"
        );
    }
    // In a debug build the heaviest mixes reach the stack budget first.
    if cfg!(debug_assertions) {
        assert!(
            reasons
                .iter()
                .any(|reason| reason == dive_symbolic::limits::CALLER_STACK_REFUSAL),
            "{reasons:?}"
        );
    }
    Ok(())
}

/// Python spends at least two frames for each depth unit the evaluator
/// spends, so chains of 600 levels with up to three nested expressions each,
/// and a plain definition chain of 2000, are past what `check.py` accepts;
/// the engine evaluates them.
#[test]
fn chains_python_accepts_are_evaluated() -> Outcome<()> {
    dive_symbolic::limits::on_engine_stack(|| {
        with_defs(&chain(2000, "{}"), |cx| {
            assert!(truth(cx, "Q0")?);
            Ok(())
        })?;
        for level in LEVELS {
            with_defs(&chain(600, level), |cx| {
                assert!(truth(cx, "Q0")?, "{level}");
                Ok(())
            })?;
        }
        Ok(())
    })
    .map_err(text)?
}

/// A module with two variables and a specification `Spec == <spec>`; the
/// document's `Next` is the action of `[][Next]_v` as the exporter reads it.
fn spec_document(spec: &str, extra: &str) -> Outcome<SymbolicInput> {
    let source = format!(
        "---- MODULE Core ----\n\
         VARIABLES x, y\n\
         vars == <<x, y>>\n\
         Init == x = 0 /\\ y = 0\n\
         Next == x' = y /\\ y' = x\n\
         {extra}\n\
         Spec == {spec}\n\
         ====\n"
    );
    let ir = lower(&source)?;
    let mut doc = document(Arc::clone(&ir))?;
    let next = ir.root_def("Next").ok_or("no Next")?;
    if let Some(position) = ir
        .nodes()
        .iter()
        .position(|node| node.expr == Expr::Def(next))
    {
        doc.next = ExprId(u32::try_from(position).map_err(|error| error.to_string())?);
    }
    doc.specification = Some("Spec".to_owned());
    Ok(doc)
}

fn check(spec: &str, extra: &str) -> Outcome<Result<(), String>> {
    let doc = spec_document(spec, extra)?;
    with_doc(&doc, &Base, &Limits::default(), |cx| {
        Ok(match spec::check_specification(cx, "Spec") {
            Ok(()) => Ok(()),
            Err(Error::Refusal(reason)) => Err(reason),
            Err(other) => return Err(text(other)),
        })
    })
}

#[test]
fn a_specification_is_init_and_a_stuttering_next() -> Outcome<()> {
    assert_eq!(check(r"Init /\ [][Next]_vars", "")?, Ok(()));
    assert_eq!(check(r"Init /\ [][Next]_<<y, x>>", "")?, Ok(()));
    assert_eq!(
        check(r"Init /\ [][Next]_<<Xs, <<y>>>>", "Xs == <<x>>")?,
        Ok(())
    );
    // Fairness after the stuttering Next leaves the reachable states. The
    // fair actions are written out: the document's Next is the first use
    // of `Next` in the module.
    for (spec, extra) in [
        (r"Init /\ [][Next]_vars /\ WF_vars(x' = y)", ""),
        (
            r"Init /\ [][Next]_vars /\ (WF_vars(x' = y) /\ \A i \in {1, 2} : SF_vars(y' = i))",
            "",
        ),
        (r"Init /\ [][Next]_vars /\ Fair", "Fair == WF_vars(x' = y)"),
        // State predicates join the document's `Init`.
        (r"x = 0 /\ (Init /\ [][Next]_vars)", ""),
        (r"(Init /\ [][Next]_vars) /\ x = 0", ""),
        (r"Init /\ ([][Next]_vars /\ WF_vars(x' = y))", ""),
        (
            r"TRUE /\ Whole",
            r"Whole == Init /\ [][Next]_vars /\ WF_vars(x' = y)",
        ),
        (
            "\n /\\ Init\n /\\ x = 0\n /\\ [][Next]_vars\n /\\ y = 0",
            "",
        ),
    ] {
        assert_eq!(check(spec, extra)?, Ok(()), "{spec}");
    }
    let refused = [
        (
            r"Init /\ [][Next]_x",
            "",
            "stuttering subscript omits variables",
        ),
        (
            r"Init /\ [][Next]_vars /\ []Init",
            "",
            "unsupported stuttering action",
        ),
        (
            r"[][Next]_vars /\ WF_vars(Next)",
            "",
            "expected always-action specification",
        ),
        (r"Init", "", "expected Init and a stuttering Next action"),
        (r"Init /\ Next", "", "expected always-action specification"),
        (r"Init /\ []Init", "", "unsupported stuttering action"),
        (
            r"x = 0 /\ (Init /\ []Init)",
            "",
            "unsupported stuttering action",
        ),
        (
            r"x = 0 /\ x' = y",
            "",
            "expected always-action specification",
        ),
        (
            "\n /\\ [][Next]_vars",
            "",
            "expected Init and a stuttering Next action",
        ),
        (
            r"Init /\ [][Other]_vars",
            "Other == x' = x /\\ y' = y",
            "unsupported stuttering action",
        ),
        (
            r"Init /\ [][Next]_<<x, {y}>>",
            "",
            "unsupported stuttering subscript",
        ),
    ];
    for (spec, extra, reason) in refused {
        assert_eq!(check(spec, extra)?, Err(reason.to_owned()), "{spec}");
    }
    Ok(())
}

#[test]
fn a_toolbox_specification_can_name_the_whole_temporal_formula() -> Outcome<()> {
    let aliases = "Inner == Init /\\ [][Next]_vars\nOuter == Inner";
    assert_eq!(check("Outer", aliases)?, Ok(()));
    let partial = aliases.replace("[Next]_vars", "[Next]_x");
    assert_eq!(
        check("Outer", &partial)?,
        Err("stuttering subscript omits variables".to_owned())
    );
    let doc = spec_document("Outer", aliases)?;
    with_doc(&doc, &Base, &Limits::default(), |cx| {
        let inner = cx.ir.root_def("Inner").ok_or("no Inner")?;
        let replaced = atom(cx, &[Key::Int(1)]);
        cx.model.overrides.insert(inner, replaced);
        assert_eq!(
            refusal(spec::check_specification(cx, "Spec"))?,
            "expected Init and a stuttering Next action"
        );
        Ok(())
    })
}

#[test]
fn a_specification_name_must_be_one_top_level_definition() -> Outcome<()> {
    let doc = spec_document(r"Init /\ [][Next]_vars", "")?;
    with_doc(&doc, &Base, &Limits::default(), |cx| {
        assert_eq!(
            refusal(spec::check_specification(cx, "Missing"))?,
            "ambiguous specification definition"
        );
        // An overridden subscript definition is not looked through.
        let vars = cx.ir.root_def("vars").ok_or("no vars")?;
        let replaced = atom(cx, &[Key::Int(1)]);
        cx.model.overrides.insert(vars, replaced);
        assert_eq!(
            refusal(spec::check_specification(cx, "Spec"))?,
            "unsupported stuttering subscript"
        );
        Ok(())
    })
}

/// The bind evaluates each `ASSUME` in order and words a false one by its
/// name, or by its position from 1.
#[test]
fn a_false_assumption_is_refused_by_name_or_position() -> Outcome<()> {
    let source =
        module("ASSUME TRUE\nASSUME Named == {1} = {1}\nASSUME {1} = {2}\nASSUME Bad == FALSE");
    let ir = lower(&source)?;
    let assumptions: Vec<NamedExpr> = ir
        .defs()
        .iter()
        .filter(|def| def.module == ir.root() && matches!(def.kind, dive_ir::DefKind::Assumption))
        .map(|def| NamedExpr {
            name: def.name.clone(),
            expr: def.body,
        })
        .collect();
    // A named ASSUME is also listed ahead as a definition of its own; the
    // document lists the four assumptions, which come last.
    let assumptions = assumptions
        .get(assumptions.len().saturating_sub(4)..)
        .ok_or("no assumptions")?
        .to_vec();
    assert_eq!(assumptions.len(), 4);
    let reason = |assumptions: Vec<NamedExpr>| -> Outcome<String> {
        let mut doc = document(Arc::clone(&ir))?;
        doc.assumptions = assumptions;
        let limits = Limits::default();
        let mut manager = Manager::new(&limits).map_err(text)?;
        let request = Request {
            input: &doc,
            type_invariant: Some("TypeInvariant"),
            order_by_path: true,
            single_partition: false,
            learned: None,
            direct_induction: false,
            defer_escapes: false,
        };
        refusal(bind::step(&mut manager, &request, &limits).map(|_| ()))
    };
    assert_eq!(
        reason(assumptions.clone())?,
        "ASSUME 3 did not evaluate to TRUE"
    );
    let named: Vec<NamedExpr> = assumptions.into_iter().skip(3).collect();
    assert_eq!(reason(named)?, "ASSUME Bad did not evaluate to TRUE");
    Ok(())
}
