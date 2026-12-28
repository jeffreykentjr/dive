//! `ENABLED` in a module whose variables an `INSTANCE` renames: a primed
//! variable belongs to the module level its expression is written in (D-081).
#![allow(clippy::expect_used, reason = "fixed test specifications")]

use std::sync::Arc;

use dive_eval::{Evaluator, Model, Options, Result, St};
use dive_value::Value;

const SOURCE: &str = r"---- MODULE Renamed ----
EXTENDS Naturals
VARIABLES x, y
---- MODULE Same ----
VARIABLE v
Can(A) == ENABLED (v' = 0 /\ A)
Own == ENABLED (v' = 3)
====
---- MODULE Other ----
VARIABLE u
Can(A) == ENABLED (u' = 0 /\ A)
Reads(A) == ENABLED (u' = A)
====
---- MODULE Constant ----
CONSTANT C
Can(A) == ENABLED (A /\ C = C)
====
---- MODULE Abs ----
VARIABLES v, w
Can(A) == ENABLED (v' = 0 /\ A)
After(A) == ENABLED (A /\ v' = 0)
CanOp(F(_)) == ENABLED (v' = 0 /\ F(1))
Is(e) == v' = e
Argument == Can(v' = 1)
First == After(v' = 1)
Defined == Can(Is(1))
Consistent == Can(v' = 0)
Tuple == Can(<<v>>' = <<1>>)
Unchanged == Can(UNCHANGED v)
Let == LET A == v' = 1 IN ENABLED (v' = 0 /\ A)
LetArgument == LET A == v' = 1 IN Can(A)
Operator == CanOp(Is)
CanFunction(f) == ENABLED (v' = 0 /\ f[1])
CanField(r) == ENABLED (v' = 0 /\ r.f[1])
Held == CanFunction([i \in {1} |-> v' = i])
HeldField == CanField([f |-> [i \in {1} |-> v' = i]])
HeldSame == CanField([f |-> [i \in {1} |-> v' = i - 1]])
HeldTuple == CanFunction(<<[i \in {1} |-> v' = i]>>[1])
HeldTwice == LET Pass(r) == CanField(r) IN Pass([f |-> [i \in {1} |-> v' = i]])
Lambda == CanOp(LAMBDA e: v' = e)
Function == LET f == [i \in {1} |-> v' = i] IN ENABLED (v' = 0 /\ f[1])
Field == LET r == [f |-> [i \in {1, 2} |-> IF i = 1 THEN v' = 1 ELSE 1 + TRUE]] IN ENABLED (v' = 0 /\ r.f[1])
Forwarded(A) == Can(A)
Twice == Forwarded(v' = 1)
Nested == ENABLED (v' = 1 /\ Can(v' = 1))
NestedOwn == ENABLED (v' = 1 /\ Can(v' = 0))
Current == Can(v = 1)
Only(A) == ENABLED (v = 0 /\ A)
OnlyOp(F(_)) == ENABLED F(1)
Moves(A) == ENABLED <<A>>_v
Both(A, C) == ENABLED (A /\ C)
Name(z) == v
S == INSTANCE Same
P(a) == INSTANCE Same WITH v <- a
Parameter == P(v)!Can(v' = 1)
ParameterConsistent == P(v)!Can(v' = 0)
ParameterNamed == P(Name(0))!Can(v' = 1)
ParameterLet == LET s(z) == v IN P(s(0))!Can(v' = 1)
ParameterNamedConsistent == LET s == v IN P(s)!Can(v' = 0)
Through(a) == P(a)!Can(v' = 0)
OtherParameter == P(w)!Can(v' = 0)
OtherParameterNever == P(w)!Can(v' = 1 /\ v' = 2)
SameName == S!Can(v' = 1)
SameConsistent == S!Can(v' = 0)
K == INSTANCE Constant WITH C <- 7
Constants == K!Can(v' = 0 /\ v' = 1)
O == INSTANCE Other WITH u <- v
Inside == Can(S!Own)
OtherLevelClashing == O!Can(v' = 1)
OtherLevel == O!Can(v' = 0)
OtherOperator == O!Can(Is(0))
OtherCurrent == O!Can(v = 1)
OtherValue == O!Reads(v)
====
---- MODULE Level ----
VARIABLES v, u
L == INSTANCE Abs WITH v <- u, w <- v
Crossed == L!Through(v)
Pair(A) == L!Both(A, v' = 0)
====
A == INSTANCE Abs WITH v <- x, w <- y
B == INSTANCE Level WITH v <- x, u <- y
Outside == A!Can(x' = 0)
OutsideSecond == A!Can(y' = 0)
OutsideOperator == A!CanOp(LAMBDA e: x' = e)
OutsideCurrent == A!Can(x = 1)
OutsideParameter == B!Crossed
OutsideOnly == A!Only(x' = 1 /\ y' = 2)
OutsideClash == A!Only(x' = 1 /\ x' = 2)
OutsideOnlyOperator == A!OnlyOp(LAMBDA e: x' = e)
OutsideMoves == A!Moves(x' = 1)
OutsideBoth == A!Both(x' = 1, x' = 1)
OutsideBothClash == A!Both(x' = 1, x' = 2)
OutsideClashing == A!Can(x' = 1)
OutsidePairClashing == B!Pair(x' = 1)
OutsidePair == B!Pair(x' = 0)
OutsideNever == A!Can(x' = 0 /\ x' = 1)
OutsideMovesNever == A!Moves(x' = 0 /\ x' = 1)
";

/// `name` of module `Abs`, instantiated with `v <- x`, or of the root module,
/// where `x` has the given value.
fn at(name: &str, x: i64, options: Options) -> Result<Value> {
    let root = name.starts_with("Outside");
    let instance = if root { "" } else { "A!" };
    let source = format!("{SOURCE}Query == {instance}{name}\n====\n");
    let analysis =
        dive_sema::analyze_source("Renamed.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let ev = Evaluator::new(Model::new(ir), options).expect("evaluator");
    let query = ev.ir().root_def("Query").expect("Query");
    ev.eval_def(
        query,
        &St::state(Arc::from([Some(x.into()), Some(0.into())])),
    )
}

#[test]
fn an_argument_of_the_same_module_names_the_instance_variable() {
    for x in [0, 1] {
        for (name, enabled) in [
            ("Argument", false),
            ("First", false),
            ("Defined", false),
            ("Consistent", true),
            ("Tuple", false),
            ("Unchanged", x == 0),
            ("Let", false),
            ("LetArgument", false),
            ("Operator", false),
            ("Lambda", false),
            ("Function", false),
            ("Field", false),
            ("Held", false),
            ("HeldField", false),
            ("HeldSame", true),
            ("HeldTuple", false),
            ("HeldTwice", false),
            ("Twice", false),
            ("Nested", false),
            ("NestedOwn", true),
            ("Current", x == 1),
            ("SameName", false),
            ("Parameter", false),
            ("ParameterConsistent", true),
            ("ParameterNamed", false),
            ("ParameterLet", false),
            ("ParameterNamedConsistent", true),
            ("SameConsistent", true),
            ("Constants", false),
            ("Inside", true),
        ] {
            assert_eq!(
                at(name, x, Options::dive()).expect(name),
                Value::Bool(enabled),
                "{name} at {x}"
            );
        }
    }
}

#[test]
fn primed_variables_of_two_module_levels_are_refused() {
    for x in [0, 1] {
        for name in [
            "OutsideClashing",
            "OutsideOperator",
            "OtherParameter",
            "OutsideParameter",
            "OtherLevelClashing",
            "OutsideMoves",
            "OtherParameterNever",
            "OutsidePairClashing",
        ] {
            let error = at(name, x, Options::dive()).expect_err(name);
            assert_eq!(
                error.class(),
                dive_eval::ErrorClass::Unsupported,
                "{name} at {x}: {error}"
            );
            assert!(
                error.to_string().contains("INSTANCE that renames"),
                "{name} at {x}: {error}"
            );
        }
        for (name, enabled) in [
            ("OutsideCurrent", x == 1),
            ("OtherCurrent", x == 1),
            ("OtherValue", true),
            // Only the argument has primed variables.
            ("OutsideOnly", x == 0),
            ("OutsideClash", false),
            ("OutsideOnlyOperator", true),
            ("OutsideBoth", true),
            ("OutsideBothClash", false),
            // False, whichever variable the instance's `v'` is.
            ("OutsideNever", false),
            ("OutsideMovesNever", false),
            // True either way: the step gives one variable one value.
            ("Outside", true),
            ("OutsideSecond", true),
            ("OutsidePair", true),
            ("OtherLevel", true),
            ("OtherOperator", true),
        ] {
            assert_eq!(
                at(name, x, Options::dive()).expect(name),
                Value::Bool(enabled),
                "{name} at {x}"
            );
        }
    }
}

/// TLC reads `v'` and the argument's `v'` as two unknowns.
#[test]
fn compat_keeps_the_answer_of_tlc() {
    for name in ["Argument", "Let", "Twice"] {
        assert_eq!(
            at(name, 0, Options::tlc()).expect(name),
            Value::TRUE,
            "{name}"
        );
    }
}

/// A module whose arguments are primed terms, so that they have another value
/// in each candidate of the `ENABLED`.
const TERMS: &str = r"---- MODULE Inner ----
EXTENDS Naturals
VARIABLES v, w
Dm == v' \in 0..2 /\ w' \in 0..2
Moves(e) == ENABLED (Dm /\ v' # e)
Eq(e) == ENABLED (Dm /\ v' = e)
Both(e) == ENABLED (Dm /\ w' = e /\ v' # e)
Late(e) == ENABLED (v' \in 0..2 /\ v' # e /\ w' = 0)
Fwd(e) == Moves(e)
Act(e) == Dm /\ v' # e
Can(A) == ENABLED (Dm /\ A)
CanF(F(_)) == ENABLED (Dm /\ F(v'))
Ang(e) == ENABLED <<Dm /\ v' # e>>_<<v, w>>
Applied(f) == ENABLED (Dm /\ v' # f[1])
====
";

/// Each formula and its value in every state.
const TERM_FORMS: [(&str, bool); 25] = [
    ("Moves(v')", false),
    ("Eq((v' + 1) % 3)", false),
    ("Eq(v')", true),
    ("Both(v')", false),
    ("Late(v')", false),
    ("Fwd(v')", false),
    ("Ang(v')", false),
    ("Moves(IF v' = 0 THEN 0 ELSE v')", false),
    ("Moves(w')", true),
    ("Moves(v)", true),
    ("LET z == v' IN ENABLED (Dm /\\ v' # z)", false),
    ("LET z == v' IN Moves(z)", false),
    ("ENABLED (LET z == v' IN Dm /\\ v' # z)", false),
    ("ENABLED (Dm /\\ LET z == v' IN v' # z)", false),
    ("ENABLED Act(v')", false),
    ("Can(~(v' = v'))", false),
    ("LET z == v' = 0 IN ENABLED (Dm /\\ ~z /\\ v' = 0)", false),
    ("LET z == v' = 0 IN Can(~z /\\ v' = 0)", false),
    ("CanF(LAMBDA l : v' # l)", false),
    ("LET z == v' IN CanF(LAMBDA l : l # z)", false),
    ("Applied([i \\in {1} |-> v'])", false),
    ("Applied([i \\in {1} |-> w'])", true),
    ("LET f == [i \\in {1} |-> v'] IN Applied(f)", false),
    (
        "ENABLED (LET f == [i \\in {1} |-> v'] IN Dm /\\ v' # f[1])",
        false,
    ),
    ("LET z == v' IN LET q == z IN Moves(q)", false),
];

#[test]
fn a_captured_primed_term_is_read_again_for_each_candidate() {
    for instance in [
        "WITH v <- x, w <- y",
        "WITH v <- y, w <- x",
        "WITH v <- x, w <- x",
        "WITH v <- (x + 1) % 3, w <- y",
    ] {
        for (form, enabled) in TERM_FORMS {
            let source = format!(
                "---- MODULE Terms ----\nEXTENDS Naturals\nVARIABLES x, y\n{}\
                 I == INSTANCE Inner {instance}\nQuery == I!P\n====\n",
                TERMS.replace("====\n", &format!("P == {form}\n====\n"))
            );
            let analysis =
                dive_sema::analyze_source("Terms.tla", &source, &dive_sema::Options::default());
            assert!(analysis.accepted(), "{form}: {:?}", analysis.diagnostics());
            let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
            let ev = Evaluator::new(Model::new(ir), Options::dive()).expect("evaluator");
            let query = ev.ir().root_def("Query").expect("Query");
            for (x, y) in [(0_i64, 0_i64), (1, 0), (2, 1)] {
                let state = St::state(Arc::from([Some(Value::from(x)), Some(Value::from(y))]));
                assert_eq!(
                    ev.eval_def(query, &state).expect(form),
                    Value::Bool(enabled),
                    "{form} {instance} at {x}, {y}"
                );
            }
        }
    }
}

/// Two instances that rename the same variables, and one inside another,
/// asked in the same state.
#[test]
fn a_captured_primed_term_belongs_to_its_own_instance() {
    let forms: Vec<String> = TERM_FORMS
        .iter()
        .enumerate()
        .map(|(at, (form, _))| format!("P{at} == {form}\n"))
        .collect();
    let queries: Vec<String> = (0..TERM_FORMS.len())
        .map(|at| format!("Q{at} == <<I!P{at}, J!P{at}, K!P{at}, M!N!P{at}, I!P{at}>>\n"))
        .collect();
    let inner = TERMS.replace("====\n", &format!("{}====\n", forms.concat()));
    let source = format!(
        "---- MODULE Several ----\nEXTENDS Naturals\nVARIABLES x, y\n{inner}\
         ---- MODULE Mid ----\nVARIABLES a, b\n\
         N == INSTANCE Inner WITH v <- a, w <- b\n====\n\
         I == INSTANCE Inner WITH v <- x, w <- y\n\
         J == INSTANCE Inner WITH v <- x, w <- y\n\
         K == INSTANCE Inner WITH v <- y, w <- x\n\
         M == INSTANCE Mid WITH a <- y, b <- x\n{}====\n",
        queries.concat()
    );
    let analysis =
        dive_sema::analyze_source("Several.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let ev = Evaluator::new(Model::new(ir), Options::dive()).expect("evaluator");
    for (x, y) in [(0_i64, 0_i64), (1, 0), (2, 1)] {
        let state = St::state(Arc::from([Some(Value::from(x)), Some(Value::from(y))]));
        for (at, (form, enabled)) in TERM_FORMS.iter().enumerate() {
            let query = ev.ir().root_def(&format!("Q{at}")).expect("query");
            assert_eq!(
                ev.eval_def(query, &state).expect(form),
                Value::tuple(vec![Value::Bool(*enabled); 5]),
                "{form} at {x}, {y}"
            );
        }
    }
}
