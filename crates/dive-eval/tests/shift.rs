//! Evaluation over shifted states (`dive_eval::hidden::shift`, issue #1848).
//!
//! A shifted state stands for every state with some prefix `p` prepended to
//! each log. Its successors must be the shifted concrete successors, and
//! each predicate the rules decide must have its concrete value; anything
//! that reads the prefix or outside the state must stay undecided or be
//! refused.

#![allow(clippy::panic, clippy::expect_used, reason = "test code")]

mod harness;

use std::path::PathBuf;

use dive_eval::hidden::shift::{EXTERNAL, TLC_LENGTH};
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

fn model_with(name: &str, module: &str, cfg: &str, opts: dive_eval::Options) -> Model {
    let dir = std::env::temp_dir().join(format!("dive-shift-{name}-{}", std::process::id()));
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
    let b = bind_model(&loaded, &cfg, opts).expect("bind");
    Model { b, dir }
}

fn model(name: &str, module: &str, cfg: &str) -> Model {
    model_with(name, module, cfg, dive_eval::Options::default())
}

fn init(b: &Bound) -> Vec<Vec<Value>> {
    let mut out = Vec::new();
    b.ev.init_states(&b.inits, &mut |s: &Successor<'_>| {
        out.push(
            s.state
                .iter()
                .map(|v| v.clone().expect("complete"))
                .collect(),
        );
        Flow::Continue
    })
    .expect("init");
    out
}

/// The concrete successors of `s` by action.
fn successors_by_action(b: &Bound, s: &[Value]) -> Vec<Vec<Vec<Value>>> {
    let s0: StateVals = s.iter().cloned().map(Some).collect();
    b.actions
        .iter()
        .map(|a| {
            let mut out = Vec::new();
            b.ev.next_states(a, &s0, 0, &mut |t: &Successor<'_>| {
                out.push(
                    t.state
                        .iter()
                        .map(|v| v.clone().expect("complete"))
                        .collect(),
                );
                Flow::Continue
            })
            .expect("next");
            out
        })
        .collect()
}

fn var(b: &Bound, name: &str) -> usize {
    b.ev.ir()
        .vars()
        .iter()
        .position(|d| b.ev.ir().decl(*d).name == name)
        .expect("variable")
}

/// The states reachable from Init in at most `depth` steps.
fn reachable(b: &Bound, depth: usize) -> Vec<Vec<Value>> {
    let mut seen = init(b);
    let mut frontier = seen.clone();
    for _ in 0..depth {
        let mut next = Vec::new();
        for s in &frontier {
            for t in successors_by_action(b, s).into_iter().flatten() {
                if !seen.contains(&t) {
                    seen.push(t.clone());
                    next.push(t);
                }
            }
        }
        frontier = next;
    }
    seen
}

/// The concrete value of the predicate `pred` at `s` (and `t`).
fn concrete(
    b: &Bound,
    pred: &dive_eval::next::Action,
    state: &[Value],
    next: Option<&[Value]>,
) -> Value {
    let plain = b.ev.hidden_session();
    let now = plain.mask(state, &[]).expect("mask");
    let after = next.map(|t| plain.mask(t, &[]).expect("mask"));
    match plain
        .eval(&pred.scope(), pred.expr(), &now, after.as_ref())
        .expect("concrete")
    {
        Abs::Known(value) => value,
        other => panic!("not concrete: {other:?}"),
    }
}

fn shifted(session: &Session, b: &Bound, s: &[Value], log: &str) -> Masked {
    session.shift(s, var(b, log)).expect("shift")
}

/// The letters the logs hold in `states`.
fn alphabet(states: &[Vec<Value>], log: usize) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    for s in states {
        let Value::Fcn(f) = &s[log] else {
            panic!("a function")
        };
        for (_, seq) in f.iter() {
            let Value::Fcn(seq) = seq else {
                panic!("a sequence")
            };
            for (_, x) in seq.iter() {
                if !out.contains(x) {
                    out.push(x.clone());
                }
            }
        }
    }
    out
}

const DRL: &str = "---- MODULE DRL ----
EXTENDS Naturals, Sequences, SequencesExt, FiniteSetsExt
CONSTANTS Servers, Values, Lag
VARIABLE cLogs
vars == <<cLogs>>
TypeOK == cLogs \\in [Servers -> Seq(Values)]
Init == cLogs \\in [Servers -> {<< >>}]
Copy(i) ==
    \\E j \\in Servers:
        /\\ Len(cLogs[j]) > Len(cLogs[i])
        /\\ LET L == (Len(cLogs[j]) - Len(cLogs[i]))
           IN  \\E l \\in L-1 .. L:
                    cLogs' = [cLogs EXCEPT ![i] = @ \\o SubSeq(cLogs[j], Len(@) + 1, Len(@) + l)]
Extend(i) ==
    /\\ \\A j \\in Servers: Len(cLogs[j]) \\leq Len(cLogs[i])
    /\\ \\E s \\in BoundedSeq(Values, Lag - Max({Len(cLogs[i]) - Len(cLogs[j]) : j \\in Servers})):
            cLogs' = [cLogs EXCEPT ![i] = @ \\o s]
Next == \\E i \\in Servers: Copy(i) \\/ Extend(i)
Abs(n) == IF n < 0 THEN -n ELSE n
BoundedLag == \\A i, j \\in Servers: Abs(Len(cLogs[i]) - Len(cLogs[j])) <= Lag
Synced == \\E i, j \\in Servers: i # j /\\ cLogs[i] = cLogs[j]
Extending == \\A s \\in Servers: IsStrictPrefix(cLogs[s], cLogs'[s]) \\/ cLogs'[s] = cLogs[s]
Moved == cLogs' # cLogs
====
";

const DRL_CFG: &str = "CONSTANTS Servers = {n1, n2, n3}\nValues = {v, w}\nLag = 2\n\
    INIT Init\nNEXT Next\nINVARIANT TypeOK BoundedLag Synced\n\
    ACTION_CONSTRAINT Extending Moved\n";

#[test]
fn the_replicated_log_is_shift_invariant() {
    on_big_stack(|| {
        let m = model("DRL", DRL, DRL_CFG);
        let b = &m.b;
        let log = var(b, "cLogs");
        let states = reachable(b, 3);
        assert!(states.len() > 10, "{}", states.len());
        let session = b.ev.shift_session(alphabet(&states, log));
        for r in &states {
            let sr = shifted(&session, b, r, "cLogs");
            for (a, concrete_next) in b.actions.iter().zip(successors_by_action(b, r)) {
                // Successors: exactly the shifted concrete ones, in order.
                let next = session
                    .successors(&a.scope(), a.expr(), &sr)
                    .expect("successors decided");
                let unshifted: Vec<Vec<Value>> = next
                    .iter()
                    .map(|t| session.unshift(&sr, t, log).expect("a shifted successor"))
                    .collect();
                assert_eq!(unshifted, concrete_next, "{r:?}");
                // ENABLED agrees.
                let enabled = session
                    .enabled(&a.scope(), a.expr(), None, &sr)
                    .expect("enabled decided");
                assert_eq!(enabled, !concrete_next.is_empty());
                // Action atoms agree on every step.
                for (t, st) in concrete_next.iter().zip(&next) {
                    for c in &b.action_constraints {
                        let v = session
                            .eval(&c.pred.scope(), c.pred.expr(), &sr, Some(st))
                            .expect("action atom decided");
                        assert_eq!(
                            v.known(),
                            Some(&concrete(b, &c.pred, r, Some(t))),
                            "{}",
                            c.name
                        );
                    }
                }
            }
            // State predicates agree.
            for c in &b.invariants {
                let v = session
                    .eval(&c.pred.scope(), c.pred.expr(), &sr, None)
                    .expect("state predicate decided");
                assert_eq!(
                    v.known(),
                    Some(&concrete(b, &c.pred, r, None)),
                    "{}",
                    c.name
                );
            }
        }
    })
    .expect("the test thread");
}

const GROW: &str = "---- MODULE Grow ----
EXTENDS Naturals, Sequences, TLC
VARIABLE f
D == {1, 2}
Init == f = [d \\in D |-> << >>]
Next == f' = [d \\in D |-> f[d] \\o <<\"a\">>]
Typed == f \\in [D -> Seq({\"a\"})]
Head1 == Len(f[1]) > 0 => Head(f[1]) = \"a\"
First == Len(f[1]) > 0 => f[1][1] = \"a\"
Short == Len(f[1]) < 5
Level == TLCGet(\"level\") < 5
Lvl == TLCGet(\"level\")
Indirect == Lvl < 5
Same == Len(f[1]) - Len(f[2]) = 0
====
";

fn invariant<'a>(b: &'a Bound, name: &str) -> &'a dive_eval::next::Action {
    &b.invariants
        .iter()
        .find(|c| c.name == name)
        .expect("invariant")
        .pred
}

fn eval_at(session: &Session, b: &Bound, name: &str, s: &Masked) -> Result<Abs, Fail> {
    let p = invariant(b, name);
    session.eval(&p.scope(), p.expr(), s, None)
}

/// The letter `"a"` that Grow's step appends.
fn letter(b: &Bound) -> Value {
    let s = &init(b)[0];
    let t = &successors_by_action(b, s)[0][0];
    let f = var(b, "f");
    let Value::Fcn(logs) = &t[f] else {
        panic!("a function")
    };
    let (_, first) = logs.iter().next().expect("a log");
    let Value::Fcn(seq) = first else {
        panic!("a sequence")
    };
    seq.iter().next().expect("a letter").1.clone()
}

const GROW_CFG: &str = "INIT Init\nNEXT Next\n\
    INVARIANT Typed Head1 First Short Level Indirect Same\n";

#[test]
fn the_prefix_alphabet_decides_sequence_membership() {
    on_big_stack(|| {
        let m = model("GrowAlphabet", GROW, GROW_CFG);
        let b = &m.b;
        let s = &init(b)[0];
        let inside = b.ev.shift_session(vec![letter(b)]);
        let sr = shifted(&inside, b, s, "f");
        assert_eq!(
            eval_at(&inside, b, "Typed", &sr).expect("decided").known(),
            Some(&Value::Bool(true))
        );
        // A prefix letter outside Seq's set: membership is not decided.
        let outside = b.ev.shift_session(vec![Value::Bool(true)]);
        let sr = shifted(&outside, b, s, "f");
        match eval_at(&outside, b, "Typed", &sr) {
            Ok(Abs::Known(v)) => panic!("decided as {v:?}"),
            Ok(_) | Err(Fail::Undecided { .. }) => {}
            Err(e) => panic!("{e}"),
        }
    })
    .expect("the test thread");
}

#[test]
fn reads_of_the_prefix_stay_undecided() {
    on_big_stack(|| {
        let m = model("GrowReads", GROW, GROW_CFG);
        let b = &m.b;
        let s = &init(b)[0];
        let session = b.ev.shift_session(vec![letter(b)]);
        let sr = shifted(&session, b, s, "f");
        for name in ["Head1", "First", "Short"] {
            match eval_at(&session, b, name, &sr) {
                Ok(Abs::Known(v)) => panic!("{name} decided as {v:?}"),
                Ok(_) | Err(Fail::Undecided { .. }) => {}
                Err(e) => panic!("{name}: {e}"),
            }
        }
        // A difference of lengths is free of the prefix.
        assert_eq!(
            eval_at(&session, b, "Same", &sr).expect("decided").known(),
            Some(&Value::Bool(true))
        );
    })
    .expect("the test thread");
}

#[test]
fn reads_outside_the_state_are_refused() {
    on_big_stack(|| {
        let m = model("GrowLevel", GROW, GROW_CFG);
        let b = &m.b;
        let s = &init(b)[0];
        let session = b.ev.shift_session(vec![letter(b)]);
        let sr = shifted(&session, b, s, "f");
        for name in ["Level", "Indirect"] {
            match eval_at(&session, b, name, &sr) {
                Err(Fail::Unsupported { what, .. }) => assert_eq!(what, EXTERNAL, "{name}"),
                other => panic!("{name}: {other:?}"),
            }
        }
    })
    .expect("the test thread");
}

const TAIL: &str = "---- MODULE Tail ----
EXTENDS Naturals, Sequences
VARIABLE f
D == {1, 2}
Init == f = [d \\in D |-> <<\"a\">>]
Next == f' = [d \\in D |-> Tail(f[d])]
====
";

#[test]
fn a_step_that_rewrites_the_prefix_is_not_a_shift() {
    on_big_stack(|| {
        let tail = model("Tail", TAIL, "INIT Init\nNEXT Next\n");
        let b = &tail.b;
        let log = var(b, "f");
        let start = &init(b)[0];
        let session = b.ev.shift_session(Vec::new());
        let sr = shifted(&session, b, start, "f");
        let step = &b.actions[0];
        match session.successors(&step.scope(), step.expr(), &sr) {
            Ok(next) => {
                for t in &next {
                    assert!(session.unshift(&sr, t, log).is_none(), "{t:?}");
                }
            }
            Err(Fail::Undecided { .. } | Fail::Unsupported { .. }) => {}
            Err(e) => panic!("{e}"),
        }
    })
    .expect("the test thread");
}

#[test]
fn tlc_integers_refuse_a_prefix_length() {
    on_big_stack(|| {
        let opts = dive_eval::Options {
            ctx: dive_value::Ctx::tlc(),
            ..dive_eval::Options::default()
        };
        let m = model_with("GrowTlc", GROW, GROW_CFG, opts);
        let b = &m.b;
        let s = &init(b)[0];
        let session = b.ev.shift_session(vec![letter(b)]);
        let sr = shifted(&session, b, s, "f");
        match eval_at(&session, b, "Same", &sr) {
            Err(Fail::Unsupported { what, .. }) => assert_eq!(what, TLC_LENGTH),
            other => panic!("{other:?}"),
        }
    })
    .expect("the test thread");
}

#[test]
fn shift_needs_a_function_of_sequences() {
    on_big_stack(|| {
        let m = model("GrowShape", GROW, GROW_CFG);
        let b = &m.b;
        let s = &init(b)[0];
        let masked = b.ev.hidden_session();
        assert!(masked.shift(s, var(b, "f")).is_err(), "a masked session");
        let session = b.ev.shift_session(Vec::new());
        let mut bad = s.clone();
        bad[var(b, "f")] = Value::Bool(true);
        assert!(session.shift(&bad, var(b, "f")).is_err(), "not a function");
    })
    .expect("the test thread");
}

/// The review's sweep (#1889): every expression the shift session decides
/// must have that value, and no evaluation error, at `σ_p(r)` for every
/// prefix `p`. A junction must not set aside an operand that can fail for
/// some `p`, and two equal terms that can fail are not equal values.
const MIX: &str = "---- MODULE Mix ----
EXTENDS Naturals, Integers, Sequences
VARIABLES f, x
D == {1, 2}
Init == x \\in {0, 1} /\\ f \\in {[d \\in D |-> <<5>>], [d \\in D |-> << >>], [d \\in D |-> IF d = 1 THEN <<5>> ELSE << >>]}
Next == UNCHANGED <<f, x>>
K1 == 10 \\div f[1][1] = 2 \\/ x = 0
K2 == \\E d \\in D : 10 \\div f[d][1] = 2 \\/ Len(f[d]) - Len(f[1]) = 0
K3 == x = 1 => (10 \\div f[1][1] = 2 \\/ x = 1)
J1 == f[1][2] = 0 \\/ x = 0
J2 == Head(f[1]) = 0 \\/ x = 0
J3 == \\A d \\in D : f[d][1] = 9 \\/ x = 0
J5 == ~(f[1][2] = 0) /\\ x = 0
X5 == \\E i \\in 1..3 : f[1][i] = 1 \\/ TRUE
T1 == Tail(f[1]) = Tail(f[2])
L1 == Len(f[1]) - Len(f[2]) = 0
L2 == f[1] = f[2]
L3 == f \\in [D -> Seq({0, 1, 5})]
L4 == f \\in [1..50000000 -> Seq({0, 1, 5})]
====
";

const MIX_NAMES: [&str; 13] = [
    "K1", "K2", "K3", "J1", "J2", "J3", "J5", "X5", "T1", "L1", "L2", "L3", "L4",
];

/// `state` with `p` prepended to every sequence of `f`.
fn prepend(b: &Bound, state: &[Value], f: usize, p: &[Value]) -> Vec<Value> {
    let Value::Fcn(logs) = &state[f] else {
        panic!("a function")
    };
    let pairs = logs
        .iter()
        .map(|(k, v)| {
            let Value::Fcn(seq) = v else {
                panic!("a sequence")
            };
            let mut out = p.to_vec();
            out.extend(seq.iter().map(|(_, x)| x.clone()));
            (k, Value::tuple(out))
        })
        .collect();
    let mut out = state.to_vec();
    out[f] = Value::fcn(pairs, b.ev.options().ctx).expect("a function");
    out
}

#[test]
fn decided_values_hold_for_every_prefix() {
    on_big_stack(|| {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {}\n", MIX_NAMES.join(" "));
        let mix = model("Mix", MIX, &cfg);
        let b = &mix.b;
        let logs = var(b, "f");
        let letters: Vec<Value> = [0_i64, 1, 5].into_iter().map(Value::from).collect();
        let prefixes: Vec<Vec<Value>> = vec![
            vec![],
            vec![letters[0].clone()],
            vec![letters[1].clone()],
            vec![letters[2].clone(), letters[2].clone()],
            vec![letters[0].clone(), letters[1].clone(), letters[2].clone()],
        ];
        let session = b.ev.shift_session(letters.clone());
        let plain = b.ev.hidden_session();
        let mut decided = 0;
        for start in init(b) {
            let sr = shifted(&session, b, &start, "f");
            for name in MIX_NAMES {
                let Ok(Abs::Known(value)) = eval_at(&session, b, name, &sr) else {
                    continue;
                };
                decided += 1;
                for p in &prefixes {
                    let longer = prepend(b, &start, logs, p);
                    let masked = plain.mask(&longer, &[]).expect("mask");
                    match eval_at(&plain, b, name, &masked) {
                        Ok(Abs::Known(w)) => assert_eq!(w, value, "{name} at {start:?} with prefix {p:?}"),
                        other => panic!("{name} decided {value:?} at {start:?}, but with prefix {p:?}: {other:?}"),
                    }
                }
            }
        }
        assert!(decided > 0, "no expression was decided");
    })
    .expect("the test thread");
}

#[test]
fn function_set_membership_does_not_enumerate_the_domain() {
    on_big_stack(|| {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT L3 L4\n";
        let m = model("MixSet", MIX, cfg);
        let b = &m.b;
        let session =
            b.ev.shift_session([0_i64, 1, 5].into_iter().map(Value::from).collect());
        let sr = shifted(&session, b, &init(b)[0], "f");
        let started = std::time::Instant::now();
        assert_eq!(
            eval_at(&session, b, "L4", &sr).expect("decided").known(),
            Some(&Value::Bool(false))
        );
        assert!(started.elapsed() < std::time::Duration::from_secs(1));
        assert_eq!(
            eval_at(&session, b, "L3", &sr).expect("decided").known(),
            Some(&Value::Bool(true))
        );
    })
    .expect("the test thread");
}
