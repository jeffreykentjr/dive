//! Transcripts of hand-built systems, without a solver.

#![allow(
    clippy::panic,
    reason = "test code: a failed expectation fails the test"
)]

use dive_ir::{ExprId, VarId};
use dive_symbolic::datum::Datum;
use dive_symbolic::system::{Action, Branch, Predicate, System, Update, VarDecl};
use dive_symbolic::term::{ArithOp, CmpOp, Frame, Term, Terms};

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
