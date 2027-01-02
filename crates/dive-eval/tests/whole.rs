//! What evaluating a call whole can read, and what it must not reach.
#![allow(clippy::expect_used, reason = "test assertions")]
use std::sync::Arc;

use dive_eval::{ConstBinding, Evaluator, Model, Options, Scope, Whole};
use dive_ir::{Expr, ExprId, Level, OpRef};

const MODULE: &str = r#"---- MODULE Whole ----
EXTENDS Integers, TLC, FiniteSetsExt, IOUtils
CONSTANTS Op(_), Loud(_), Now, Noise
VARIABLE v
Loop(a) == LET RECURSIVE G(_) G(k) == IF k = 0 THEN a ELSE G(k - 1) IN G(2)
Apply(F(_), a) == LET RECURSIVE G(_) G(k) == IF k = 0 THEN F(a) ELSE G(k - 1) IN G(2)
Read(a) == a + v
Next(a) == a + v'
Shout(a) == PrintT(a)
Level == TLCGet("level")
Reads == v
Prints == PrintT(1)
Held(a) == SumSet({1, 2})
Table(a) == LET f[i \in 0..2] == IF i = 0 THEN a ELSE f[i - 1] IN f[1]
Inner(a) == LET f[i \in 0..2] == IF i = 0 THEN a ELSE f[i - 1] IN SumSet({f[1]})
---- MODULE In ----
CONSTANT C, P(_)
Plain == C
Primed == C'
Applied == P(1)
====
I(a) == INSTANCE In WITH C <- a, P <- Loud
J(a) == INSTANCE In WITH C <- a, P <- Op
K(a) == INSTANCE In WITH C <- a, P <- LAMBDA b : b
"#;

fn evaluator(body: &str) -> Evaluator {
    let source = format!("{MODULE}{body}\n====\n");
    let analysis = dive_sema::analyze_source("Whole.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{body}: {:?}", analysis.diagnostics());
    let mut model = Model::new(Arc::new(dive_ir::lower(&analysis).expect("IR")));
    for (constant, target) in [
        ("Op", "Read"),
        ("Loud", "Shout"),
        ("Now", "Reads"),
        ("Noise", "Prints"),
    ] {
        let target = model.ir.root_def(target).expect("target");
        let index = model
            .ir
            .consts()
            .iter()
            .position(|c| model.ir.decl(*c).name == constant)
            .expect("constant");
        model.constants[index] = Some(ConstBinding::Def(target));
    }
    Evaluator::new(model, Options::tlc()).expect("evaluator")
}

/// `X` as a whole, in the scope of its definition.
fn whole(body: &str) -> Option<Whole> {
    let ev = evaluator(&format!("X == {body}"));
    let (scope, expr) = root(&ev);
    ev.scope_whole(&scope, expr)
}

/// The body of the operator that `X` calls, in the scope of that call.
fn held(body: &str) -> Option<Whole> {
    let ev = evaluator(&format!("X == {body}"));
    let (scope, expr) = root(&ev);
    let (scope, def) = ev.scope_call(&scope, expr).expect("call");
    let mut scope = scope;
    let mut expr = ev.ir().def(def).body;
    if let Expr::Let { body, .. } = ev.ir().expr(expr) {
        scope = ev.scope_let(&scope, expr).expect("LET");
        expr = *body;
    }
    ev.scope_whole(&scope, expr)
}

fn root(ev: &Evaluator) -> (Scope, ExprId) {
    let def = ev.ir().root_def("X").expect("X");
    (ev.scope(def).expect("scope"), ev.ir().def(def).body)
}

fn level(whole: Option<Whole>) -> Option<Level> {
    whole.map(|whole| {
        assert!(whole.decided, "{whole:?}");
        whole.level
    })
}

#[test]
fn the_level_is_that_of_everything_reached() {
    for (body, expected) in [
        ("Loop(1)", Level::Constant),
        ("Loop(v)", Level::State),
        ("Loop(v')", Level::Action),
        ("Loop(v)'", Level::Action),
        ("SumSet({1, 2})", Level::Constant),
        ("SumSet({1, v})", Level::State),
        ("Apply(Read, 1)", Level::State),
        ("Apply(Next, 1)", Level::Action),
        ("Apply(LAMBDA a : a, 1)", Level::Constant),
        ("Op(1)", Level::State),
        ("Apply(Op, 1)", Level::State),
        ("K(1)!Plain", Level::Constant),
        // What an instance puts in counts, whether it is read or not.
        ("J(1)!Plain", Level::State),
        ("J(v)!Plain", Level::State),
        ("K(1)!Primed", Level::Action),
        ("J(1)!Applied", Level::State),
        ("Table(v)", Level::State),
        ("Table(v')", Level::Action),
        ("Inner(v')", Level::Action),
        // The time is fixed for a run.
        ("Loop(JavaTime)", Level::Constant),
        ("Loop(Now)", Level::State),
        ("UNCHANGED Loop(1)", Level::Action),
        ("Loop(1)' = 1", Level::Action),
        ("LET a == 1 IN a' = 1", Level::Action),
        ("<<Loop(1) = 1>>_v", Level::Action),
        ("[Loop(1) = 1]_v", Level::Action),
    ] {
        assert_eq!(level(whole(body)), Some(expected), "{body}");
    }
}

#[test]
fn what_is_no_function_of_the_step_is_refused() {
    for body in [
        "PrintT(1)",
        "Loop(PrintT(1))",
        "Apply(Shout, 1)",
        "Apply(PrintT, 1)",
        "Apply(LAMBDA a : Shout(a), 1)",
        "Loud(1)",
        "Apply(Loud, 1)",
        "I(1)!Applied",
        "I(1)!Plain",
        "Level",
        "Loop(TLCGet(\"level\"))",
        "Loop(RandomElement({1}))",
        "Loop(IOEnv)",
        "Loop(Noise)",
        "Apply(TLCGet, \"level\")",
        "[]Loop(TRUE)",
        "Loop(ENABLED (v' = 1))",
        "(v' = 1) \\cdot (v' = 2)",
        "LET f[i \\in 0..2] == IF i = 0 THEN v' ELSE f[i - 1] IN f[1]",
        "LET f[i \\in 0..2] == IF i = 0 THEN v' ELSE f[i - 1] IN SumSet({f[1]})",
    ] {
        assert_eq!(whole(body), None, "{body}");
    }
}

/// A recursive function can reach itself through a recursive operator.
#[test]
fn a_function_that_reaches_itself_is_looked_into_once() {
    let nest = |base: &str| {
        format!(
            "LET RECURSIVE G(_) G(a) == IF a = 0 THEN {base} ELSE \
             LET u[c \\in 0..2] == IF c = 0 THEN G(a - 1) ELSE u[c - 1] + 1 IN u[2] IN G(2)"
        )
    };
    assert_eq!(level(whole(&nest("1"))), Some(Level::Constant));
    assert_eq!(level(whole(&nest("v"))), Some(Level::State));
    assert_eq!(whole(&nest("v'")), None);
    assert_eq!(whole(&nest("PrintT(1)")), None);
    // Three definitions that reach one another: an operator and two functions.
    let three = |base: &str| {
        format!(
            "LET RECURSIVE G(_) G(a) == IF a = 0 THEN {base} ELSE \
             LET u[c \\in 0..2] == IF c = 0 THEN \
             LET w[d \\in 0..1] == IF d = 0 THEN G(a - 1) ELSE w[d - 1] + 1 IN w[1] \
             ELSE u[c - 1] + 1 IN u[2] IN G(2)"
        )
    };
    assert_eq!(level(whole(&three("1"))), Some(Level::Constant));
    assert_eq!(level(whole(&three("v"))), Some(Level::State));
    assert_eq!(whole(&three("v'")), None);
    assert_eq!(whole(&three("PrintT(1)")), None);
}

/// What the scope holds counts, whether the expression reads it or not.
#[test]
fn a_scope_counts_with_all_it_holds() {
    let action = held("Held(v')").expect("an action");
    assert_eq!(action.level, Level::Action);
    assert_eq!(action.captured, Level::Action);
    assert!(!action.decided);
    // The function is made on the step it is evaluated on.
    let function = held("Table(v')").expect("an action");
    assert_eq!((function.level, function.decided), (Level::Action, false));
    for (body, captured) in [("Held(1)", Level::Constant), ("Held(v)", Level::State)] {
        let whole = held(body).expect(body);
        assert_eq!(
            (whole.level, whole.captured),
            (captured, captured),
            "{body}"
        );
        assert!(whole.decided, "{body}");
    }
    assert_eq!(held("Held(PrintT(1))"), None);
    assert_eq!(
        held("Table(v)").map(|whole| whole.level),
        Some(Level::State)
    );
}

#[test]
fn an_operator_counts_as_its_body() {
    let ev = evaluator("X == TRUE");
    let (scope, _) = root(&ev);
    let level = |name| {
        let def = ev.ir().root_def(name).expect(name);
        ev.scope_whole_operator(&scope, &OpRef::Def(def))
            .map(|whole| whole.level)
    };
    assert_eq!(level("Read"), Some(Level::State));
    assert_eq!(level("Next"), Some(Level::Action));
    assert_eq!(level("Shout"), None);
}
