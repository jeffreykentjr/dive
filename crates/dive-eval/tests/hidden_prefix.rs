//! Evaluation over sequences whose shared prefix is hidden
//! (`dive_eval::hidden::Prefix`, issue #1848).
//!
//! The model's initial states are the sequences `P \o r_i` for three
//! prefixes `P` and the same rests `r_i`; a second group, `logs2`, has the
//! same rests over its own prefix `Q`, equal to `P` in one state only.
//! Each rule that decides is checked against the concrete value in every
//! one of them; each form left undecided has concrete values that differ
//! between two of them, the counterexample to deciding it.

#![allow(clippy::panic, clippy::expect_used, reason = "test code")]

mod harness;

use std::path::{Path, PathBuf};

use dive_eval::St;
use dive_eval::hidden::{Abs, Fail, Masked, Prefix, Session};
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

fn model(name: &str, cfg: &str) -> Model {
    let dir = std::env::temp_dir().join(format!("dive-prefix-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join("Logs.tla");
    std::fs::write(&path, LOGS).expect("write module");
    let community = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/community-modules");
    let loaded = harness::load(&path, &[community]).expect("load");
    let cfg = dive_config::parse(cfg).into_config().expect("cfg");
    let b = bind_model(&loaded, &cfg, dive_eval::Options::default()).expect("bind");
    Model { b, dir }
}

const LOGS: &str = "---- MODULE Logs ----
EXTENDS Integers, Sequences, SequencesExt
VARIABLES logs, logs2
Ps == <<<<>>, <<9>>, <<9, 8>>>>
Qs == <<<<7, 7>>, <<9>>, <<7>>>>
R == <<<<5, 1>>, <<5, 2, 3>>>>
Init == \\E i \\in 1..3 :
          /\\ logs = [s \\in {1, 2} |-> Ps[i] \\o R[s]]
          /\\ logs2 = [s \\in {1, 2} |-> Qs[i] \\o R[s]]
Copy == logs' = [logs EXCEPT ![1] = @ \\o SubSeq(logs[2], Len(@) + 1, Len(@) + 1)] /\\ UNCHANGED logs2
Grow == logs' = [logs EXCEPT ![2] = Append(@, 4)] /\\ UNCHANGED logs2
Next == Copy \\/ Grow
Lt == Len(logs[1]) < Len(logs[2])
Geq == Len(logs[2]) >= Len(logs[1]) + 1
Diff == Len(logs[2]) - Len(logs[1]) = 1
LenEq == Len(logs[1]) + 1 = Len(logs[2])
Sub == SubSeq(logs[2], Len(logs[1]), Len(logs[2])) = <<2, 3>>
SubEmpty == SubSeq(logs[2], Len(logs[2]) + 1, Len(logs[2])) = <<>>
Index == logs[2][Len(logs[1]) + 1] = 3
Concat == Len(logs[1] \\o <<7>>) = Len(logs[2])
AppendNeq == Append(logs[1], 3) # logs[2]
AppendEq == logs[1] \\o <<2>> = Append(logs[1], 2)
Neq == logs[1] # logs[2]
Prefix == IsPrefix(logs[1], logs[1] \\o <<4>>)
PrefixSelf == IsPrefix(logs[1], logs[1])
NotPrefix == ~IsPrefix(logs[1], logs[2])
Strict == IsStrictPrefix(logs[1], Append(logs[1], 4)) /\\ ~IsStrictPrefix(logs[1], logs[1])
Lcp == LongestCommonPrefix({logs[s] : s \\in {1, 2}}) \\o <<1>> = logs[1]
LcpLen == Len(LongestCommonPrefix({logs[s] : s \\in {1, 2}})) + 1 = Len(logs[1])
Drop == [s \\in {1, 2} |-> SubSeq(logs[s], Len(LongestCommonPrefix({logs[t] : t \\in {1, 2}})) + 1, Len(logs[s]))] = <<<<1>>, <<2, 3>>>>
LenConst == Len(logs[1]) = 2
LenConstLt == Len(logs[1]) < 3
ConstLen == 3 - Len(logs[1]) = 1
IndexLow == logs[1][1] = 5
SubSeqLow == SubSeq(logs[1], 1, 1) = <<5>>
EqPlain == logs[1] = <<5, 1>>
HeadP == Head(logs[1]) = 5
FrontConcat == Len(<<7>> \\o logs[1]) = 3
PlainPrefix == IsPrefix(<<9>>, logs[1])
LcpMixed == Len(LongestCommonPrefix({logs[1], <<>>})) - Len(logs[1]) = -2
GroupsLen == Len(logs[1]) - Len(logs2[1]) = 0
GroupsEq == logs[1] = logs2[1]
GroupsPrefix == IsPrefix(logs[1], logs2[1])
LenMinus == Len(logs[2]) - 1 = Len(logs[1])
AppendHead == Append(logs[1], Head(logs[1])) = Append(logs[1], 5)
SubPast == SubSeq(logs[2], Len(logs[2]), Len(logs[2]) + 1)
====
";

const DECIDED: &[&str] = &[
    "Lt",
    "Geq",
    "Diff",
    "LenEq",
    "Sub",
    "SubEmpty",
    "Index",
    "Concat",
    "AppendNeq",
    "AppendEq",
    "Neq",
    "Prefix",
    "PrefixSelf",
    "NotPrefix",
    "Strict",
    "Lcp",
    "LcpLen",
    "Drop",
    "LenMinus",
];

const UNDECIDED: &[&str] = &[
    "LenConst",
    "LenConstLt",
    "ConstLen",
    "IndexLow",
    "SubSeqLow",
    "EqPlain",
    "HeadP",
    "FrontConcat",
    "PlainPrefix",
    "LcpMixed",
    "GroupsLen",
    "GroupsEq",
    "GroupsPrefix",
    "AppendHead",
];

fn cfg(names: &[&str]) -> String {
    let mut s = "INIT Init\nNEXT Next\n".to_owned();
    for n in names {
        s.push_str("INVARIANT ");
        s.push_str(n);
        s.push('\n');
    }
    s
}

fn init(b: &Bound) -> Vec<Vec<Value>> {
    let mut out = Vec::new();
    b.ev.init_states(&b.inits, &mut |s: &Successor<'_>| {
        let state: StateVals = s.state.into();
        out.push(state.iter().map(|v| v.clone().expect("complete")).collect());
        Flow::Continue
    })
    .expect("init");
    assert_eq!(out.len(), 3, "one initial state per prefix");
    out
}

fn var(b: &Bound, name: &str) -> usize {
    b.ev.ir()
        .vars()
        .iter()
        .position(|d| b.ev.ir().decl(*d).name == name)
        .expect("variable")
}

fn logs(b: &Bound) -> usize {
    var(b, "logs")
}

fn seq(items: &[i64]) -> Value {
    Value::tuple(items.iter().map(|&i| Value::Int(i)).collect())
}

/// The prefix group of variable `name` in `state`: both of its logs,
/// hiding all but their rests `<<5, 1>>` and `<<5, 2, 3>>`.
fn group(b: &Bound, name: &str, state: &[Value]) -> Prefix {
    let v = var(b, name);
    let first = dive_eval::hidden::sequence_items(
        state[v]
            .as_fcn()
            .and_then(|f| f.apply(&Value::Int(1)))
            .expect("logs[1]"),
    )
    .expect("a sequence");
    Prefix {
        var: v,
        paths: vec![vec![Value::Int(1)], vec![Value::Int(2)]],
        len: first.len() - 2,
    }
}

fn masked(b: &Bound, session: &Session, state: &[Value]) -> Masked {
    session
        .mask_with(
            state,
            &[],
            &[group(b, "logs", state), group(b, "logs2", state)],
        )
        .expect("mask")
}

fn concrete(b: &Bound, i: usize, state: &[Value]) -> Value {
    let pred = &b.invariants[i].pred;
    let st = St::state(state.iter().cloned().map(Some).collect());
    b.ev.eval_scoped(&pred.scope(), pred.expr(), &st)
        .expect("concrete value")
}

#[test]
fn each_canceling_rule_agrees_with_every_prefix() {
    on_big_stack(|| {
        let m = model("decided", &cfg(DECIDED));
        let b = &m.b;
        let session = b.ev.hidden_session();
        for state in init(b) {
            let ms = masked(b, &session, &state);
            for (i, name) in DECIDED.iter().enumerate() {
                let pred = &b.invariants[i].pred;
                let got = session.eval(&pred.scope(), pred.expr(), &ms, None);
                let want = concrete(b, i, &state);
                assert_eq!(want, Value::TRUE, "{name} is written to hold");
                match got {
                    Ok(Abs::Known(v)) => assert_eq!(v, want, "{name} at {state:?}"),
                    other => panic!("{name} is decided at {state:?}: {other:?}"),
                }
            }
        }
    })
    .expect("the test thread");
}

#[test]
fn each_form_that_reads_the_prefix_stays_undecided() {
    on_big_stack(|| {
        let m = model("undecided", &cfg(UNDECIDED));
        let b = &m.b;
        let session = b.ev.hidden_session();
        let states = init(b);
        for (i, name) in UNDECIDED.iter().enumerate() {
            // The counterexample: two prefixes with different values.
            let values: Vec<Value> = states.iter().map(|s| concrete(b, i, s)).collect();
            assert!(
                values.iter().any(|v| *v != values[0]),
                "{name} differs between prefixes: {values:?}"
            );
            for state in &states {
                let ms = masked(b, &session, state);
                let pred = &b.invariants[i].pred;
                let got = session.eval(&pred.scope(), pred.expr(), &ms, None);
                assert!(
                    matches!(got, Ok(Abs::Hidden(_)) | Err(Fail::Undecided { .. })),
                    "{name} must stay undecided: {got:?}"
                );
            }
        }
    })
    .expect("the test thread");
}

/// The concrete successors of `state`.
fn successors(b: &Bound, state: &[Value]) -> Vec<Vec<Value>> {
    let s0: StateVals = state.iter().cloned().map(Some).collect::<Vec<_>>().into();
    let mut out = Vec::new();
    for a in &b.actions {
        b.ev.next_states(a, &s0, 0, &mut |s: &Successor<'_>| {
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

fn covers(b: &Bound, t: &Masked, c: &[Value]) -> bool {
    t.iter().zip(c).all(|(a, v)| {
        a.as_ref()
            .expect("assigned")
            .covers(v, &b.ev)
            .expect("comparable")
    })
}

#[test]
fn successors_keep_the_prefix_and_cover_every_prefix() {
    on_big_stack(|| {
        let m = model("steps", &cfg(&[]));
        let b = &m.b;
        let session = b.ev.hidden_session();
        let v = logs(b);
        for state in init(b) {
            let ms = masked(b, &session, &state);
            let mut next = Vec::new();
            for a in &b.actions {
                next.extend(
                    session
                        .successors(&a.scope(), a.expr(), &ms)
                        .expect("decided"),
                );
            }
            let concrete = successors(b, &state);
            assert_eq!(next.len(), concrete.len());
            for c in &concrete {
                assert!(next.iter().any(|t| covers(b, t, c)), "uncovered {c:?}");
            }
            for t in &next {
                assert!(concrete.iter().any(|c| covers(b, t, c)), "spurious {t:?}");
                let logs = t[v].as_ref().expect("assigned");
                for k in [1, 2] {
                    let p = logs
                        .part(&[Value::Int(k)])
                        .and_then(Abs::prefixed)
                        .expect("a hidden prefix");
                    assert!(p.rest().iter().all(Abs::is_known));
                }
            }
        }
    })
    .expect("the test thread");
}

#[test]
fn a_successor_lands_when_its_moved_elements_agree() {
    on_big_stack(|| {
        let m = model("lands", &cfg(&[]));
        let b = &m.b;
        let session = b.ev.hidden_session();
        let v = logs(b);
        let ctx = b.ev.options().ctx;
        let state = &init(b)[0];
        let ms = masked(b, &session, state);
        let copy = &b.actions[0];
        let next = session
            .successors(&copy.scope(), copy.expr(), &ms)
            .expect("decided");
        let [t] = &next[..] else {
            panic!("one Copy step: {next:?}")
        };
        // P \o <<5, 1, 3>> and P \o <<5, 2, 3>>: <<5>> joins the prefix.
        let logs = t[v].as_ref().expect("assigned");
        let paths = [vec![Value::Int(1)], vec![Value::Int(2)]];
        let landed = logs
            .hide_prefix(&paths, &[2, 2], ctx)
            .expect("rebuilt")
            .expect("the moved elements agree");
        let both = |a: &[i64], c: &[i64]| Value::tuple(vec![seq(a), seq(c)]);
        assert!(
            landed
                .covers(&both(&[7, 5, 1, 3], &[7, 5, 2, 3]), &b.ev)
                .expect("comparable")
        );
        assert!(
            landed
                .covers(&both(&[1, 3], &[2, 3]), &b.ev)
                .expect("comparable")
        );
        // One prefix for the group: two different ones are not covered.
        assert!(
            !landed
                .covers(&both(&[7, 1, 3], &[6, 2, 3]), &b.ev)
                .expect("comparable")
        );
        // A rest that does not end in the kept elements is not covered.
        assert!(
            !landed
                .covers(&both(&[7, 1, 4], &[7, 2, 3]), &b.ev)
                .expect("comparable")
        );
        // Moving <<5, 1>> from one and <<5>> from the other is no common prefix.
        assert!(
            logs.hide_prefix(&paths, &[1, 2], ctx)
                .expect("rebuilt")
                .is_none()
        );
        // Keeping more than the rest would move part of P back.
        assert!(
            logs.hide_prefix(&paths, &[4, 3], ctx)
                .expect("rebuilt")
                .is_none()
        );
    })
    .expect("the test thread");
}

/// `SubSeq` past the end of the rest: concretely out of range, and never
/// decided from the rest alone.
#[test]
fn a_subseq_past_the_end_of_the_rest_stays_undecided() {
    on_big_stack(|| {
        let m = model("past", &cfg(&["SubPast"]));
        let b = &m.b;
        let session = b.ev.hidden_session();
        let pred = &b.invariants[0].pred;
        for state in init(b) {
            let st = St::state(state.iter().cloned().map(Some).collect());
            assert!(b.ev.eval_scoped(&pred.scope(), pred.expr(), &st).is_err());
            let ms = masked(b, &session, &state);
            let got = session.eval(&pred.scope(), pred.expr(), &ms, None);
            assert!(
                matches!(got, Err(Fail::Undecided { .. })),
                "SubPast must stay undecided: {got:?}"
            );
        }
    })
    .expect("the test thread");
}
