//! Transcripts of hand-built systems, without a solver.

#![allow(
    clippy::panic,
    reason = "test code: a failed expectation fails the test"
)]

use dive_ir::{ExprId, VarId};
use dive_symbolic::datum::Datum;
use dive_symbolic::system::{Action, Branch, Choice, Predicate, System, Update, VarDecl};
use dive_symbolic::term::{ArithOp, BindId, CmpOp, Frame, Infinite, SetOp, Term, Terms};

use crate::{Answer, Question, Verdict, bounded, induction};

/// `x = 0`, `x' = x + 1` while `x < last`, with the invariant `x < limit`
/// and `x \in {0, 1, 2}` as its type conjunct.
fn counter(last: i64, limit: i64, check_deadlock: bool) -> System {
    let mut terms = Terms::default();
    let number = |terms: &mut Terms, n: i64| terms.intern(Term::Const(Datum::Int(n.into())));
    let zero = number(&mut terms, 0);
    let one = number(&mut terms, 1);
    let last = number(&mut terms, last);
    let limit = number(&mut terms, limit);
    let small = terms.intern(Term::Const(Datum::set(
        (0..3).map(|n| Datum::Int(n.into())).collect(),
    )));
    let x = terms.intern(Term::Read {
        var: VarId(0),
        frame: Frame::Current,
    });
    let yes = terms.intern(Term::Const(Datum::Bool(true)));
    let next = terms.intern(Term::Arith(ArithOp::Add, vec![x, one]));
    let guard = terms.intern(Term::Compare(CmpOp::Lt, x, last));
    let typed = terms.intern(Term::Member(x, small));
    let below = terms.intern(Term::Compare(CmpOp::Lt, x, limit));
    let branch = |guard, value| Branch {
        choices: Vec::new(),
        guard,
        updates: vec![Update::Assign(value)],
        faults: Vec::new(),
    };
    let invariant = |name: &str, holds| Predicate {
        name: name.to_owned(),
        holds,
        faults: Vec::new(),
    };
    System {
        init: vec![branch(yes, zero)],
        actions: vec![Action {
            name: "Next".to_owned(),
            location: ExprId(0),
            branches: vec![branch(guard, next)],
        }],
        invariants: vec![invariant("Type", typed), invariant("Below", below)],
        constraints: Vec::new(),
        action_constraints: Vec::new(),
        assumptions: Vec::new(),
        check_deadlock,
        symmetry: None,
        atom_order: Vec::new(),
        vars: vec![VarDecl {
            id: VarId(0),
            name: "x".to_owned(),
        }],
        terms,
    }
}

fn questions(system: &System, bound: u32) -> Vec<(Question, usize)> {
    let obligations = bounded(system, bound).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        obligations.script.matches("(check-sat)").count(),
        obligations.checks.len()
    );
    obligations
        .checks
        .iter()
        .map(|check| (check.question.clone(), check.step))
        .collect()
}

#[test]
fn a_deterministic_violation_is_asked_at_its_depth() {
    let below = Question::Violation("Below".to_owned());
    assert_eq!(questions(&counter(2, 3, false), 2), []);
    assert_eq!(questions(&counter(2, 2, false), 2), [(below, 2)]);
}

#[test]
fn deadlock_is_asked_only_when_checked() {
    assert_eq!(questions(&counter(2, 3, false), 2), []);
    assert_eq!(
        questions(&counter(2, 3, true), 2),
        [(Question::Deadlock, 2)]
    );
}

#[test]
fn the_induction_step_starts_from_every_typed_state() {
    let [base, step] = induction(&counter(2, 3, false)).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(base.verdict(&[]), Verdict::Holds);
    assert!(step.script.contains("(declare-const"), "{}", step.script);
    assert!(
        step.checks
            .iter()
            .any(|check| check.question == Question::Violation("Below".to_owned()))
    );
    let answers = vec![Answer::Unknown; step.checks.len()];
    assert!(matches!(step.verdict(&answers), Verdict::Unknown(_)));
}

#[test]
fn a_witness_reads_the_states_from_the_model() {
    let [_, step] = induction(&counter(2, 3, false)).unwrap_or_else(|error| panic!("{error}"));
    let at = step.checks.len() - 1;
    let script = step.witness_script(at).unwrap_or_default();
    let (_, symbols) = script
        .split_once("(get-value (")
        .unwrap_or_else(|| panic!("{script}"));
    let mut reply = String::new();
    for name in symbols.trim_end().trim_end_matches(')').split_whitespace() {
        let integer = script.contains(&format!("(define-fun {name} () Int"));
        let value = if integer { "(- 4)" } else { "true" };
        for part in ["(", name, " ", value, ")"] {
            reply.push_str(part);
        }
    }
    assert!(step.witness(at, &format!("sat\n({reply})\n")).is_some());
}

/// `seen' = seen \cup {<<x>>}` with `x` symbolic: the set grows by one
/// member a step, not twofold.
#[test]
fn a_set_of_symbolic_members_does_not_double_at_each_step() {
    let script_bytes = |bound| {
        let mut system = counter(2, 3, false);
        let terms = &mut system.terms;
        let x = terms.intern(Term::Read {
            var: VarId(0),
            frame: Frame::Current,
        });
        let seen = terms.intern(Term::Read {
            var: VarId(1),
            frame: Frame::Current,
        });
        let empty = terms.intern(Term::Const(Datum::set(Vec::new())));
        let yes = terms.intern(Term::Const(Datum::Bool(true)));
        let item = terms.intern(Term::Tuple(vec![x]));
        let one = terms.intern(Term::Enumerate(vec![(yes, item)]));
        let grown = terms.intern(Term::SetOp(SetOp::Union, seen, one));
        let any = terms.intern(Term::Const(Datum::set(
            (0..2).map(|n| Datum::Int(n.into())).collect(),
        )));
        system.vars.push(VarDecl {
            id: VarId(1),
            name: "seen".to_owned(),
        });
        system.invariants.clear();
        system.init = vec![Branch {
            choices: vec![Choice {
                bind: BindId(0),
                domain: any,
            }],
            guard: yes,
            updates: vec![
                Update::Assign(terms.intern(Term::Bound(BindId(0)))),
                Update::Assign(empty),
            ],
            faults: Vec::new(),
        }];
        let step = Branch {
            choices: Vec::new(),
            guard: yes,
            updates: vec![Update::Assign(x), Update::Assign(grown)],
            faults: Vec::new(),
        };
        system.actions[0].branches = vec![step.clone(), step];
        let obligations = bounded(&system, bound).unwrap_or_else(|error| panic!("{error}"));
        obligations.script.len()
    };
    // Quadratic in the bound at worst; doubling would give a factor near 256.
    assert!(script_bytes(12) < 30 * script_bytes(4));
}

/// TLC's errors that no fault records must reach the solver: a set whose
/// members do not compare, and a record compared with a tuple.
#[test]
fn values_that_do_not_compare_are_asked_as_faults() {
    for mixed in [true, false] {
        let mut system = counter(2, 3, false);
        let terms = &mut system.terms;
        let x = terms.intern(Term::Read {
            var: VarId(0),
            frame: Frame::Current,
        });
        let yes = terms.intern(Term::Const(Datum::Bool(true)));
        let other = if mixed { yes } else { x };
        let set = terms.intern(Term::Enumerate(vec![(yes, x), (yes, other)]));
        let holds = terms.intern(Term::Member(x, set));
        system.invariants[0].holds = holds;
        let obligations = bounded(&system, 1).unwrap_or_else(|error| panic!("{error}"));
        let asks = obligations
            .checks
            .iter()
            .any(|check| matches!(check.question, Question::Fault));
        assert_eq!(asks, mixed, "{mixed}");
    }
}

#[test]
fn the_induction_step_asks_for_deadlock_when_checked() {
    for checked in [true, false] {
        let [_, step] =
            induction(&counter(2, 3, checked)).unwrap_or_else(|error| panic!("{error}"));
        let asks = step
            .checks
            .iter()
            .any(|check| check.question == Question::Deadlock);
        assert_eq!(asks, checked);
    }
}

/// Comparisons TLC fails on below the top level of their operands.
#[test]
fn nested_values_that_do_not_compare_are_asked_as_faults() {
    let mut system = counter(2, 3, false);
    let terms = &mut system.terms;
    let x = terms.intern(Term::Read {
        var: VarId(0),
        frame: Frame::Current,
    });
    let yes = terms.intern(Term::Const(Datum::Bool(true)));
    let one = terms.intern(Term::Const(Datum::Int(1.into())));
    let a = terms.intern(Term::Const(Datum::Str("a".into())));
    let ones = terms.intern(Term::Const(Datum::set(vec![Datum::Int(1.into())])));
    let is_one = terms.intern(Term::Eq(x, one));
    let tuple_a = terms.intern(Term::Tuple(vec![a]));
    let tuple_flag = terms.intern(Term::Tuple(vec![is_one]));
    let tuple_x = terms.intern(Term::Tuple(vec![x]));
    let set_x = terms.intern(Term::Enumerate(vec![(yes, x)]));
    let set_a = terms.intern(Term::Enumerate(vec![(yes, a)]));
    let set_tuple = terms.intern(Term::Enumerate(vec![(yes, tuple_x)]));
    let functions = terms.intern(Term::FunctionSet(ones, ones));
    let none = terms.intern(Term::Const(Datum::set(Vec::new())));
    let unbuilt = terms.intern(Term::Interval(x, a));
    let either = terms.intern(Term::SetOp(SetOp::Union, ones, unbuilt));
    let flags = terms.intern(Term::Enumerate(vec![(yes, is_one)]));
    let mixed_union = terms.intern(Term::SetOp(SetOp::Union, flags, ones));
    let mixed_difference = terms.intern(Term::SetOp(SetOp::Difference, set_x, set_a));
    let inner = terms.intern(Term::SetOp(SetOp::Union, set_x, set_a));
    let mixed_intersection = terms.intern(Term::SetOp(SetOp::Intersect, none, inner));
    // `[a : {}, b : x .. "a"]`, as the lowering writes a record set.
    let first = terms.intern(Term::Bound(BindId(0)));
    let second = terms.intern(Term::Bound(BindId(1)));
    let record = terms.intern(Term::Record(vec![
        ("a".to_owned(), first),
        ("b".to_owned(), second),
    ]));
    let product = terms.intern(Term::Product {
        binds: vec![(BindId(0), none), (BindId(1), unbuilt)],
        body: record,
    });
    // TLC asks `SUBSET` about each member of the other operand, and puts an
    // enumerated operand of a union first.
    let model = terms.intern(Term::Const(Datum::set(vec![Datum::Model("m".into())])));
    let powerset = terms.intern(Term::PowerSet(set_x));
    let asked = terms.intern(Term::SetOp(SetOp::Difference, model, powerset));
    let kept = terms.intern(Term::SetOp(SetOp::Intersect, powerset, model));
    let nat = terms.intern(Term::Infinite(Infinite::Nat));
    let nested = terms.intern(Term::Enumerate(vec![(yes, set_x)]));
    let after_nat = terms.intern(Term::SetOp(SetOp::Union, nat, nested));
    // A record set is not enumerated in TLC, so `Int` is asked for the
    // record first and cannot say.
    let item = terms.intern(Term::Bound(BindId(2)));
    let field = terms.intern(Term::Record(vec![("a".to_owned(), item)]));
    let record_set = terms.intern(Term::Product {
        binds: vec![(BindId(2), set_x)],
        body: field,
    });
    let entry = terms.intern(Term::Record(vec![("a".to_owned(), x)]));
    let int = terms.intern(Term::Infinite(Infinite::Int));
    let after_int = terms.intern(Term::SetOp(SetOp::Union, int, record_set));
    // A constant may stand for a record set the configuration substitutes.
    let substituted = terms.intern(Term::Const(Datum::set(vec![Datum::Record(vec![(
        "a".to_owned(),
        Datum::Int(1.into()),
    )])])));
    let after_substituted = terms.intern(Term::SetOp(SetOp::Union, int, substituted));
    let cases = [
        (terms.intern(Term::Member(entry, after_substituted)), true),
        (terms.intern(Term::Member(entry, after_int)), true),
        (terms.intern(Term::Member(x, asked)), true),
        (terms.intern(Term::Subset(none, kept)), true),
        (terms.intern(Term::Member(x, after_nat)), true),
        (terms.intern(Term::Eq(tuple_a, tuple_flag)), true),
        (terms.intern(Term::Eq(set_tuple, set_x)), true),
        (terms.intern(Term::Eq(set_x, set_a)), true),
        (terms.intern(Term::Member(x, functions)), true),
        // Nothing is looked up in the right side, which TLC still builds.
        (terms.intern(Term::Subset(none, unbuilt)), true),
        (terms.intern(Term::Member(x, either)), true),
        // The operator compares across its operands, though neither the
        // empty left side nor the empty intersection is looked into.
        (terms.intern(Term::Subset(none, mixed_union)), true),
        (terms.intern(Term::Subset(none, mixed_difference)), true),
        (terms.intern(Term::Member(x, mixed_intersection)), true),
        (terms.intern(Term::Member(x, product)), true),
        (terms.intern(Term::Eq(tuple_x, tuple_x)), false),
    ];
    for (holds, faults) in cases {
        system.invariants[0].holds = holds;
        let asks = questions(&system, 0)
            .iter()
            .any(|(question, _)| *question == Question::Fault);
        assert_eq!(asks, faults, "{:?}", system.terms.get(holds));
    }
}

#[test]
fn branch_filters_restrict_prefixes_but_deadlock_uses_the_original_relation() {
    let run = |last, limit, blocked| {
        let sys = counter(last, limit, true);
        crate::bounded_filtered(&sys, 2, |s, _| s != blocked, |_, _| true)
            .unwrap_or_else(|error| panic!("{error}"))
            .checks
    };
    assert_eq!(run(2, 2, 1), []);
    let checks = run(1, 2, 2);
    assert_eq!(checks.len(), 1);
    assert_eq!(checks[0].question, Question::Deadlock);
    assert_eq!(checks[0].step, 1);
    let checks = run(2, 1, 2);
    assert_eq!(checks[0].question, Question::Violation("Below".to_owned()));
    assert_eq!(checks[0].step, 1);
}

#[test]
fn invariant_filters_use_zero_based_depth_and_index() {
    let sys = counter(2, 1, false);
    let run = |pair| {
        crate::bounded_filtered(&sys, 2, |_, _| true, |s, i| (s, i) == pair)
            .unwrap_or_else(|error| panic!("{error}"))
            .checks
    };
    assert_eq!(run((2, 0)), []);
    assert_eq!(run((0, 1)), []);
    let checks = run((2, 1));
    assert_eq!(checks.len(), 1);
    assert_eq!(checks[0].question, Question::Violation("Below".to_owned()));
    assert_eq!(checks[0].step, 2);
    assert!(matches!(
        crate::bounded_filtered(&sys, 2, |s, _| s != 0, |_, _| true),
        Err(reason) if reason.contains("all initial branches")
    ));
}

#[test]
fn integer_steps_close_the_guard_before_negating_it_for_deadlock() {
    let mut system = counter(2, 3, true);
    let bind = BindId(8);
    let domain = system.terms.intern(Term::Infinite(Infinite::Nat));
    let n = system.terms.intern(Term::Bound(bind));
    let x = system.terms.intern(Term::Read {
        var: VarId(0),
        frame: Frame::Current,
    });
    let choice = system.terms.intern(Term::Compare(CmpOp::Gt, n, x));
    let step = &mut system.actions[0].branches[0];
    step.choices.push(Choice { bind, domain });
    step.guard = choice;
    step.updates = vec![Update::Assign(n)];
    let obligations = bounded(&system, 1).unwrap_or_else(|e| panic!("{e}"));
    let text = &obligations.script;
    assert!(text.starts_with("(set-logic NIA)\n"));
    assert!(text.contains("(declare-const c2 Int)"));
    assert!(text.contains("(>= q0 0)"));
    assert!(text.contains("(> q0 0)"));
    assert!(text.contains("(exists ((q0 Int))"));
    assert_eq!(obligations.checks[0].question, Question::Deadlock);
    let witness = obligations.witness_script(0).unwrap_or_default();
    assert!(witness.contains("(exists ((q0 Int))"));
    assert_eq!(witness.matches("(check-sat)").count(), 1);
    assert!(!witness.contains("(declare-const c3 Bool)"));

    // With no deadlock question a single free witness per step suffices.
    system.check_deadlock = false;
    let query = bounded(&system, 1).unwrap_or_else(|e| panic!("{e}"));
    assert!(query.script.starts_with("(set-logic QF_NIA)\n"));
    assert!(!query.script.contains("(exists "));
    assert!(query.script.contains("(>= c2 0)"));
}

#[test]
fn inner_integer_witnesses_depend_on_outer_binders() {
    use dive_symbolic::term::QuantKind;
    let mut system = counter(2, 3, false);
    let terms = &mut system.terms;
    let ints = terms.intern(Term::Infinite(Infinite::Int));
    let x = terms.intern(Term::Bound(BindId(0)));
    let y = terms.intern(Term::Bound(BindId(1)));
    let above = terms.intern(Term::Compare(CmpOp::Gt, y, x));
    let inner = terms.intern(Term::Quant {
        kind: QuantKind::Exists,
        bind: BindId(1),
        domain: ints,
        body: above,
    });
    let outer = terms.intern(Term::Quant {
        kind: QuantKind::Forall,
        bind: BindId(0),
        domain: ints,
        body: inner,
    });
    system.invariants[1].holds = outer;
    let query = bounded(&system, 0).unwrap_or_else(|e| panic!("{e}"));
    let script = &query.script;
    assert!(
        script.contains("((q0 Int)(q1 Int)) Bool (> q1 q0)"),
        "{script}"
    );
    assert!(
        script.contains("((q0 Int)) Bool (exists ((q1 Int))"),
        "{script}"
    );
    assert!(script.contains("() Bool (forall ((q0 Int))"), "{script}");
    assert!(!script.contains("(declare-const q"));
    assert_eq!(query.checks.len(), 1);
    assert!(matches!(
        query.verdict(&[Answer::Unknown]),
        Verdict::Unknown(_)
    ));
}

#[test]
fn even_a_universal_integer_test_checks_for_an_undefined_instance_first() {
    use dive_symbolic::term::QuantKind;
    let mut system = counter(2, 3, false);
    let terms = &mut system.terms;
    let nat = terms.intern(Term::Infinite(Infinite::Nat));
    let n = terms.intern(Term::Bound(BindId(0)));
    let one = terms.intern(Term::Const(Datum::Int(1.into())));
    let quotient = terms.intern(Term::Arith(ArithOp::Div, vec![one, n]));
    let valid = terms.intern(Term::Compare(CmpOp::Le, quotient, one));
    system.invariants[1].holds = terms.intern(Term::Quant {
        kind: QuantKind::Forall,
        bind: BindId(0),
        domain: nat,
        body: valid,
    });
    let query = bounded(&system, 0).unwrap_or_else(|e| panic!("{e}"));
    assert!(
        query.script.contains("(exists ((q0 Int))"),
        "{}",
        query.script
    );
    assert!(query.script.contains("(forall ((q0 Int))"));
    assert_eq!(query.checks[0].question, Question::Fault);
    assert!(matches!(
        query.verdict(&[Answer::Sat, Answer::Unsat]),
        Verdict::Unknown(_)
    ));
}

/// The first state's questions about `x = left`, `x' = x` with an invariant
/// that compares `left` with `right` and holds if they differ.
fn compared(left: Datum, right: Datum, member: bool) -> usize {
    let mut system = counter(2, 3, false);
    let terms = &mut system.terms;
    let start = terms.intern(Term::Const(left));
    let x = terms.intern(Term::Read {
        var: VarId(0),
        frame: Frame::Current,
    });
    let yes = terms.intern(Term::Const(Datum::Bool(true)));
    let other = terms.intern(Term::Const(right));
    let same = if member {
        let set = terms.intern(Term::Enumerate(vec![(yes, other)]));
        terms.intern(Term::Member(x, set))
    } else {
        terms.intern(Term::Eq(x, other))
    };
    let differs = terms.intern(Term::Not(same));
    system.init[0].updates = vec![Update::Assign(start)];
    system.actions[0].branches[0].guard = yes;
    system.actions[0].branches[0].updates = vec![Update::Assign(x)];
    system.invariants = vec![Predicate {
        name: "Differs".to_owned(),
        holds: differs,
        faults: Vec::new(),
    }];
    questions(&system, 1).len()
}

/// TLC stops at a comparison of a typed model value with anything but a
/// model value of its type or an untyped one (#2795).
#[test]
fn a_typed_model_value_compares_only_within_its_type() {
    let model = |name: &str| Datum::Model(name.to_owned());
    let one = || Datum::Int(1.into());
    let text = || Datum::Str("a".to_owned());
    for member in [false, true] {
        for (left, right) in [
            (model("A_1"), one()),
            (one(), model("A_1")),
            (model("A_1"), text()),
            (model("A_1"), Datum::Bool(true)),
            (model("A_1"), Datum::set(vec![one()])),
            (model("A_1"), Datum::Tuple(vec![one()])),
            (model("A_1"), model("B_1")),
            (Datum::Tuple(vec![model("A_1")]), Datum::Tuple(vec![one()])),
            (Datum::set(vec![model("A_1")]), Datum::set(vec![text()])),
        ] {
            assert_ne!(
                compared(left.clone(), right.clone(), member),
                0,
                "{left:?} with {right:?} is not asked about"
            );
        }
        for (left, right) in [
            (model("A_1"), model("A_2")),
            (model("A_1"), model("m")),
            (model("m"), one()),
            (model("A_"), text()),
            (model("m"), Datum::set(vec![one()])),
        ] {
            assert_eq!(
                compared(left.clone(), right.clone(), member),
                0,
                "{left:?} with {right:?} is asked about"
            );
        }
    }
}
