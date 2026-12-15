//! Evaluation over states with hidden parts (`dive_eval::hidden`).
//!
//! Each model's initial state is masked at some paths. The masked
//! successors must cover every concrete successor, decisions on hidden data
//! must be undecided, and values computed from hidden data must be hidden.

#![allow(clippy::panic, clippy::expect_used, reason = "test code")]

mod harness;

use std::path::PathBuf;

use dive_eval::hidden::{Abs, Fail, Masked, Session};
use dive_eval::next::{Flow, StateVals, Successor};
use dive_value::Value;
use harness::model::{Bound, bind_model, on_big_stack};

struct Model {
    b: Bound,
    dir: PathBuf,
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn model(name: &str, module: &str, cfg: &str) -> Model {
    let dir = std::env::temp_dir().join(format!("dive-hidden-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let header = module
        .split_whitespace()
        .skip_while(|w| *w != "MODULE")
        .nth(1)
        .expect("a module header");
    let path = dir.join(format!("{header}.tla"));
    std::fs::write(&path, module).expect("write module");
    let loaded = harness::load(&path, &[]).expect("load");
    let cfg = dive_config::parse(cfg).into_config().expect("cfg");
    let b = bind_model(&loaded, &cfg, dive_eval::Options::default()).expect("bind");
    Model { b, dir }
}

fn init(b: &Bound) -> Vec<StateVals> {
    let mut out = Vec::new();
    b.ev.init_states(&b.inits, &mut |s: &Successor<'_>| {
        out.push(s.state.into());
        Flow::Continue
    })
    .expect("init");
    out
}

fn concrete_successors(b: &Bound, s0: &StateVals) -> Vec<Vec<Value>> {
    let mut out = Vec::new();
    for a in &b.actions {
        b.ev.next_states(a, s0, 0, &mut |s: &Successor<'_>| {
            out.push(
                s.state
                    .iter()
                    .map(|v| v.clone().expect("complete"))
                    .collect(),
            );
            Flow::Continue
        })
        .expect("next");
    }
    out
}

fn masked_successors(b: &Bound, session: &Session, m: &Masked) -> Result<Vec<Masked>, Fail> {
    let mut out = Vec::new();
    for a in &b.actions {
        out.extend(session.successors(&a.scope(), a.expr(), m)?);
    }
    Ok(out)
}

fn var(b: &Bound, name: &str) -> usize {
    b.ev.ir()
        .vars()
        .iter()
        .position(|d| b.ev.ir().decl(*d).name == name)
        .expect("variable")
}

fn values(s: &StateVals) -> Vec<Value> {
    s.iter().map(|v| v.clone().expect("complete")).collect()
}

/// The field key `name` of the records in the sequence `seq`.
fn field(seq: &Value, name: &str) -> Value {
    let Value::Fcn(f) = seq else {
        panic!("a sequence")
    };
    for (_, r) in f.iter() {
        if let Value::Fcn(r) = r {
            for (k, _) in r.iter() {
                if matches!(&k, Value::Str(a) if a.as_str() == name) {
                    return k;
                }
            }
        }
    }
    panic!("no field {name}")
}

/// Every concrete successor is covered by some masked successor, and every
/// masked successor covers some concrete one.
fn assert_covers(b: &Bound, masked: &[Masked], concrete: &[Vec<Value>]) {
    let covers = |m: &Masked, c: &[Value]| {
        m.iter().zip(c).all(|(a, v)| {
            a.as_ref()
                .expect("assigned")
                .covers(v, &b.ev)
                .expect("comparable")
        })
    };
    for c in concrete {
        assert!(masked.iter().any(|m| covers(m, c)), "uncovered {c:?}");
    }
    for m in masked {
        assert!(concrete.iter().any(|c| covers(m, c)), "spurious {m:?}");
    }
    assert_eq!(masked.len(), concrete.len());
}

const GHOST: &str = "---- MODULE Ghost ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = h + 1
====
";

#[test]
fn a_counter_the_view_drops_stays_hidden() {
    on_big_stack(|| {
        let m = model("Ghost", GHOST, "INIT Init\nNEXT Next\n");
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let h = var(b, "h");
        let x = var(b, "x");
        let masked = session.mask(&values(s0), &[(h, Vec::new())]).expect("mask");
        let next = masked_successors(b, &session, &masked).expect("decided");
        assert_eq!(next.len(), 1);
        assert!(matches!(next[0][h], Some(Abs::Hidden(_))));
        assert!(matches!(&next[0][x], Some(Abs::Known(Value::Int(1)))));
        assert_covers(b, &next, &concrete_successors(b, s0));
    })
    .expect("the test thread");
}

const GUARDED: &str = "---- MODULE Guarded ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == IF h > 3 THEN x' = 0 /\\ h' = h ELSE x' = 1 /\\ h' = h + 1
====
";

#[test]
fn a_decision_on_hidden_data_is_undecided() {
    on_big_stack(|| {
        let m = model("Guarded", GUARDED, "INIT Init\nNEXT Next\n");
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let masked = session
            .mask(&values(s0), &[(var(b, "h"), Vec::new())])
            .expect("mask");
        let r = masked_successors(b, &session, &masked);
        assert!(matches!(r, Err(Fail::Undecided { .. })), "{r:?}");
    })
    .expect("the test thread");
}

const TYPED: &str = "---- MODULE Typed ----
EXTENDS Integers
VARIABLES x, f
Init == x = 0 /\\ f = [i \\in 1..6 |-> 0]
Next == x' = 1 - x /\\ UNCHANGED f
TypeOK == f \\in [1..6 -> 0..40]
====
";

/// A value with hidden parts is not compared with each element of a lazy
/// set: `[1..6 -> 0..40]` has 41^6 elements, more than an enumeration
/// allows, so enumerating it fails, and no answer it could give is known.
#[test]
fn membership_of_hidden_data_in_a_lazy_set_is_not_enumerated() {
    on_big_stack(|| {
        let m = model("Typed", TYPED, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n");
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let f = var(b, "f");
        let paths: Vec<(usize, Vec<Value>)> = (1..=6).map(|i| (f, vec![Value::Int(i)])).collect();
        let masked = session.mask(&values(s0), &paths).expect("mask");
        let pred = &b.invariants[0].pred;
        let r = session.eval(&pred.scope(), pred.expr(), &masked, None);
        assert!(
            matches!(r, Ok(Abs::Hidden(_)) | Err(Fail::Undecided { .. })),
            "{r:?}"
        );
    })
    .expect("the test thread");
}

const MAIL: &str = "---- MODULE Mail ----
EXTENDS Integers, Sequences
VARIABLES inbox, clock, n
Init == /\\ inbox = << [type |-> \"pl\", vc |-> 0], [type |-> \"tok\", q |-> 2, vc |-> 0] >>
        /\\ clock = 0
        /\\ n = 0
Payloads == Len(SelectSeq(inbox, LAMBDA m : m.type = \"pl\"))
Send == /\\ n < 2
        /\\ clock' = clock + 1
        /\\ inbox' = Append(inbox, [type |-> \"pl\", vc |-> clock'])
        /\\ n' = n + 1
Recv == /\\ \\E j \\in 1..Len(inbox) :
              /\\ inbox[j].type = \"pl\"
              /\\ clock' = clock + inbox[j].vc
              /\\ inbox' = [k \\in 1..(Len(inbox) - 1) |-> IF k < j THEN inbox[k] ELSE inbox[k + 1]]
        /\\ UNCHANGED n
Pass == /\\ \\E j \\in 1..Len(inbox) :
              /\\ inbox[j].type = \"tok\"
              /\\ inbox' = [inbox EXCEPT ![j].q = @ + Payloads, ![j].vc = clock]
        /\\ UNCHANGED <<clock, n>>
Next == Send \\/ Recv \\/ Pass
Strip == [k \\in 1..Len(inbox) |->
            IF inbox[k].type = \"pl\" THEN [type |-> \"pl\"]
            ELSE [type |-> \"tok\", q |-> inbox[k].q]]
View == <<Strip, n>>
Peek == inbox[1].vc = 0
====
";

fn mail_mask(b: &Bound, s0: &[Value]) -> Vec<(usize, Vec<Value>)> {
    let inbox = var(b, "inbox");
    let mut paths = vec![(var(b, "clock"), Vec::new())];
    let Value::Fcn(f) = &s0[inbox] else {
        panic!("inbox is a sequence")
    };
    let vc = field(&s0[inbox], "vc");
    for (k, _) in f.iter() {
        paths.push((inbox, vec![k, vc.clone()]));
    }
    paths
}

#[test]
fn record_fields_the_view_drops_stay_hidden_and_known_fields_decide() {
    on_big_stack(|| {
        let m = model("Mail", MAIL, "INIT Init\nNEXT Next\nVIEW View\n");
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let v0 = values(s0);
        let masked = session.mask(&v0, &mail_mask(b, &v0)).expect("mask");
        let next = masked_successors(b, &session, &masked).expect("decided");
        assert_covers(b, &next, &concrete_successors(b, s0));
        // The VIEW reads only known parts.
        let view = b.view.as_ref().expect("view");
        let v = session
            .eval(&view.pred.scope(), view.pred.expr(), &masked, None)
            .expect("view decided");
        assert!(v.is_known(), "{v:?}");
        // Every successor's dropped parts are hidden, its kept parts known.
        let inbox = var(b, "inbox");
        let vc = field(&v0[inbox], "vc");
        for t in &next {
            for p in t[inbox].as_ref().expect("assigned").hidden_paths() {
                assert_eq!(p.last(), Some(&vc), "{p:?}");
            }
            assert!(matches!(t[var(b, "clock")], Some(Abs::Hidden(_))));
        }
    })
    .expect("the test thread");
}

#[test]
fn a_predicate_reading_a_dropped_field_is_undecided() {
    on_big_stack(|| {
        let m = model("Peek", MAIL, "INIT Init\nNEXT Next\nINVARIANT Peek\n");
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let v0 = values(s0);
        let masked = session.mask(&v0, &mail_mask(b, &v0)).expect("mask");
        let peek = &b.invariants[0].pred;
        let r = session.eval(&peek.scope(), peek.expr(), &masked, None);
        let Ok(Abs::Hidden(_)) = r else {
            panic!("a comparison with a dropped field is hidden: {r:?}");
        };
    })
    .expect("the test thread");
}

const STEP: &str = "---- MODULE Step ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h = 0
Move == x' = 1 - x /\\ h' = h + 1
Tick == x' = x /\\ h' = h + 1
Next == Move \\/ Tick
Changed == vars' # vars
====
";

#[test]
fn a_step_is_decided_by_the_known_parts_of_its_subscript() {
    on_big_stack(|| {
        let m = model(
            "Step",
            STEP,
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Changed\n",
        );
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let masked = session
            .mask(&values(s0), &[(var(b, "h"), Vec::new())])
            .expect("mask");
        let next = masked_successors(b, &session, &masked).expect("decided");
        assert_eq!(next.len(), 2);
        let changed = &b.action_constraints[0].pred;
        let x = var(b, "x");
        let moves = |t: &Masked| matches!(&t[x], Some(Abs::Known(Value::Int(1))));
        let mv = next.iter().find(|t| moves(t)).expect("a Move step");
        let tick = next.iter().find(|t| !moves(t)).expect("a Tick step");
        // The Move step changes x, so it is a step of vars whatever h is.
        let r = session.eval(&changed.scope(), changed.expr(), &masked, Some(mv));
        assert!(matches!(r, Ok(Abs::Known(Value::Bool(true)))), "{r:?}");
        // The Tick step changes only h: whether vars changed depends on it.
        let r = session.eval(&changed.scope(), changed.expr(), &masked, Some(tick));
        assert!(matches!(r, Ok(Abs::Hidden(_))), "{r:?}");
    })
    .expect("the test thread");
}

#[test]
fn an_action_holds_on_the_steps_it_takes() {
    on_big_stack(|| {
        let m = model(
            "Steps",
            STEP,
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Move\nACTION_CONSTRAINT Tick\n",
        );
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let masked = session
            .mask(&values(s0), &[(var(b, "h"), Vec::new())])
            .expect("mask");
        let next = masked_successors(b, &session, &masked).expect("decided");
        let x = var(b, "x");
        let moves = |t: &Masked| matches!(&t[x], Some(Abs::Known(Value::Int(1))));
        let mv = next.iter().find(|t| moves(t)).expect("a Move step");
        let tick = next.iter().find(|t| !moves(t)).expect("a Tick step");
        let holds = |i: usize, t: &Masked| {
            let a = &b.action_constraints[i].pred;
            session.eval(&a.scope(), a.expr(), &masked, Some(t))
        };
        // `h' = h + 1` holds on both steps, whatever h is; x decides.
        for (i, t, want) in [
            (0, mv, true),
            (0, tick, false),
            (1, mv, false),
            (1, tick, true),
        ] {
            let got = holds(i, t);
            assert!(
                matches!(got, Ok(Abs::Known(Value::Bool(holds))) if holds == want),
                "{i} {want}: {got:?}"
            );
        }
    })
    .expect("the test thread");
}

const WRAP: &str = "---- MODULE Wrap ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = IF h > 3 THEN 0 ELSE h + 1
Same == h' = IF h > 3 THEN 0 ELSE h + 1
====
";

#[test]
fn a_value_chosen_by_hidden_data_is_hidden_and_recomputable() {
    on_big_stack(|| {
        let m = model(
            "Wrap",
            WRAP,
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Same\n",
        );
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let h = var(b, "h");
        let masked = session.mask(&values(s0), &[(h, Vec::new())]).expect("mask");
        let next = masked_successors(b, &session, &masked).expect("decided");
        assert_eq!(next.len(), 1);
        assert!(matches!(next[0][h], Some(Abs::Hidden(_))));
        assert_covers(b, &next, &concrete_successors(b, s0));
        let same = &b.action_constraints[0].pred;
        let r = session.eval(&same.scope(), same.expr(), &masked, Some(&next[0]));
        assert!(matches!(r, Ok(Abs::Known(Value::Bool(true)))), "{r:?}");
    })
    .expect("the test thread");
}

const ENABLED: &str = "---- MODULE Enabled ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Up == x < 1 /\\ x' = x + 1 /\\ h' = h + 1
Next == Up \\/ UNCHANGED <<x, h>>
CanUp == ENABLED Up
====
";

#[test]
fn enabled_is_decided_when_the_guards_read_known_data() {
    on_big_stack(|| {
        let m = model(
            "Enabled",
            ENABLED,
            "INIT Init\nNEXT Next\nINVARIANT CanUp\n",
        );
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let masked = session
            .mask(&values(s0), &[(var(b, "h"), Vec::new())])
            .expect("mask");
        let can = &b.invariants[0].pred;
        let r = session.eval(&can.scope(), can.expr(), &masked, None);
        assert!(matches!(r, Ok(Abs::Known(Value::Bool(true)))), "{r:?}");
    })
    .expect("the test thread");
}

#[test]
fn a_state_with_nothing_hidden_has_the_concrete_successors() {
    on_big_stack(|| {
        let m = model("Plain", MAIL, "INIT Init\nNEXT Next\n");
        let b = &m.b;
        let session = b.ev.hidden_session();
        let s0 = &init(b)[0];
        let masked = session.mask(&values(s0), &[]).expect("mask");
        let next = masked_successors(b, &session, &masked).expect("decided");
        assert!(
            next.iter()
                .all(|t| t.iter().all(|v| v.as_ref().is_some_and(Abs::is_known)))
        );
        assert_covers(b, &next, &concrete_successors(b, s0));
    })
    .expect("the test thread");
}

/// Masking many paths of one variable at once hides the same parts as
/// hiding them one at a time: a part hides everything below it, and a path
/// to a key the value lacks changes nothing.
#[test]
fn a_mask_of_many_paths_hides_what_hiding_each_in_turn_hides() {
    on_big_stack(|| {
        let fixture = model(
            "mask-batch",
            "---- MODULE MaskBatch ----
EXTENDS Integers
VARIABLES f, y
Init == f = [i \\in 1..4 |-> [j \\in 1..3 |-> i * j]] /\\ y = 7
Next == UNCHANGED <<f, y>>
====
",
            "INIT Init\nNEXT Next\n",
        );
        let b = &fixture.b;
        let s0 = values(&init(b)[0]);
        let (fv, yv) = (var(b, "f"), var(b, "y"));
        let int = |i: i64| Value::from(i);
        let paths = vec![
            (fv, vec![int(1), int(2)]),
            (fv, vec![int(1)]),
            (fv, vec![int(2), int(3)]),
            (fv, vec![int(2), int(1)]),
            (fv, vec![int(3), int(9)]),
            (fv, vec![int(9)]),
            (fv, vec![int(4), int(1)]),
            (fv, vec![int(4), int(1)]),
        ];
        let session = b.ev.hidden_session();
        let masked = session.mask(&s0, &paths).expect("mask");
        let mut one_by_one = Abs::Known(s0[fv].clone());
        for (_, path) in &paths {
            one_by_one = one_by_one.hide(path, b.ev.options().ctx).expect("hide");
        }
        let got = masked[fv].as_ref().expect("f");
        let mut want = one_by_one.hidden_paths();
        let mut have = got.hidden_paths();
        want.sort_by_key(|p| format!("{p:?}"));
        have.sort_by_key(|p| format!("{p:?}"));
        assert_eq!(have, want);
        let mut expected = vec![
            vec![int(1)],
            vec![int(2), int(1)],
            vec![int(2), int(3)],
            vec![int(4), int(1)],
        ];
        expected.sort_by_key(|p| format!("{p:?}"));
        assert_eq!(have, expected);
        assert!(got.covers(&s0[fv], &b.ev).expect("covers"));
        assert_eq!(masked[yv].as_ref().and_then(Abs::known), Some(&s0[yv]));
    })
    .expect("big stack");
}
