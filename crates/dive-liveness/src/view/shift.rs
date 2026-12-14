//! Liveness over a `VIEW` that drops the common prefix of a function of
//! sequences (issue #1848), such as the Examples'
//! `MCDistributedReplicatedLog`, whose `VIEW` removes the longest common
//! prefix of every server's log.
//!
//! Masking ([`super`]) cannot certify such a `VIEW`: the dropped part is a
//! prefix of each sequence, not a fixed set of positions. Instead, write
//! `σ_p(s)` for the state `s` with the sequence `p` prepended to every
//! sequence of the variable `f`, `cp(s)` for the longest common prefix of
//! `s`'s sequences and `red(s)` for `s` without it, so `s = σ_{cp(s)}(red(s))`.
//!
//! **The certificate**, for each class with representative `a`,
//! `r = red(a)` and `c = cp(a)`, and every `p` over the alphabet `A` of
//! letters in the generated states:
//!
//! 1. *Merge.* Every generated successor in the model, and every initial
//!    state, has the `red` of its class's representative. So the `VIEW`'s
//!    classes are no coarser than `red`'s.
//! 2. *Next.* The successors of `σ_p(r)`, from the shift evaluator
//!    ([`dive_eval::hidden::shift`]), are `σ_p(t)` for exactly the `t` with
//!    `σ_c(t)` a generated successor of `a`, action by action, and
//!    `σ_c(t)` is in the model exactly when `σ_p(t)` is for every `p`. The
//!    generated successors are compared both with this evaluator's and with
//!    Core's.
//! 3. *Atoms.* Every state atom is decided at `σ_p(r)`, every action atom on
//!    each step `(σ_p(r), σ_p(t))` and on the stutter, and every atom
//!    checked on steps that leave the model at those successors. The
//!    initial-state atoms are decided at each initial class.
//!
//! A value the shift evaluator decides holds for every `p`, and `p = c`
//! gives the representative's own value, which Core computed. So every
//! reachable state `σ_q(r)` of the class has the representative's atoms
//! and successors `σ_q(t)` in the same classes (by 1, `red(σ_q(t)) =
//! red(t)`), and the quotient is exact. When `CHECK_DEADLOCK` is on, 2
//! also gives `σ_p(r)` a successor exactly when `r` has one.

use dive_eval::St;
use dive_eval::hidden::{Fail, Masked};
use dive_eval::next::{Flow, Successor};
use dive_model::Model;
use dive_value::Value;

use super::{Certifier, Quotient, Uncertified, unread};
use crate::formula::AtomKind;
use crate::plan::PredicateAtom;

/// A `VIEW` certified by shifting: the variable whose sequences share the
/// prefix the `VIEW` drops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shifted {
    /// The variable, by [`dive_ir::VarId`] index.
    pub var: usize,
}

/// The sequences of `value` as lists, if it is a function of sequences with
/// a nonempty domain.
fn logs(value: &Value) -> Option<Vec<(Value, Vec<Value>)>> {
    let Value::Fcn(f) = value else {
        return None;
    };
    if f.is_empty() {
        return None;
    }
    f.iter()
        .map(|(k, v)| match v {
            Value::Fcn(s) if s.is_empty() => Some((k, Vec::new())),
            Value::Fcn(s) => s.as_tuple().map(|t| (k, t.to_vec())),
            _ => None,
        })
        .collect()
}

/// `cp(state)` and `red(state)` for the variable `var`.
///
/// # Errors
/// The variable is not a function of sequences, or a value cannot be
/// rebuilt.
pub fn reduce(
    model: &Model,
    state: &[Value],
    var: usize,
) -> Result<(Vec<Value>, Vec<Value>), String> {
    let logs = state
        .get(var)
        .and_then(logs)
        .ok_or("the shifted variable is not a function of sequences")?;
    let mut common: Option<Vec<Value>> = None;
    for (_, s) in &logs {
        common = Some(match common {
            None => s.clone(),
            Some(c) => c
                .into_iter()
                .zip(s)
                .take_while(|(a, b)| a == *b)
                .map(|(a, _)| a)
                .collect(),
        });
    }
    let common = common.unwrap_or_default();
    let pairs = logs
        .into_iter()
        .map(|(k, s)| (k, Value::tuple(s[common.len()..].to_vec())))
        .collect();
    let f = Value::fcn(pairs, model.evaluator.options().ctx).map_err(|e| e.to_string())?;
    let mut red = state.to_vec();
    red[var] = f;
    Ok((common, red))
}

/// `state` with `prefix` prepended to every sequence of `var`.
///
/// # Errors
/// The variable is not a function of sequences.
pub fn prepend(
    model: &Model,
    state: &[Value],
    var: usize,
    prefix: &[Value],
) -> Result<Vec<Value>, String> {
    let logs = state
        .get(var)
        .and_then(logs)
        .ok_or("the shifted variable is not a function of sequences")?;
    let pairs = logs
        .into_iter()
        .map(|(k, s)| {
            let mut out = prefix.to_vec();
            out.extend(s);
            (k, Value::tuple(out))
        })
        .collect();
    let f = Value::fcn(pairs, model.evaluator.options().ctx).map_err(|e| e.to_string())?;
    let mut out = state.to_vec();
    out[var] = f;
    Ok(out)
}

/// A generated successor: its action, state and whether it is in the model.
struct Generated {
    action: usize,
    state: Vec<Value>,
    in_model: bool,
}

/// Certifies `graph` by shifting, as [`super::certify_steps`] does by
/// masking (see the module documentation). It applies when exactly one
/// variable is a function of sequences in every class representative.
///
/// # Errors
/// [`Uncertified`].
pub fn certify_shift<'a, 'b>(
    model: &Model,
    atoms: impl IntoIterator<Item = &'a PredicateAtom>,
    steps: impl IntoIterator<Item = &'a PredicateAtom>,
    initial: impl IntoIterator<Item = &'b PredicateAtom>,
    graph: &mut dyn Quotient,
    stop: &mut dyn FnMut() -> bool,
) -> Result<Shifted, Uncertified> {
    let Some(view) = &model.view else {
        return Err(Uncertified::Read(
            "a shifted VIEW certificate without a VIEW".into(),
        ));
    };
    let outside: Vec<&PredicateAtom> = steps.into_iter().collect();
    let atoms: Vec<&PredicateAtom> = atoms.into_iter().chain(outside.iter().copied()).collect();
    let mut c = Certifier {
        model,
        session: model.evaluator.hidden_session(),
        view: &view.pred,
        atoms,
        outside,
        initial: initial.into_iter().collect(),
        stop: std::cell::RefCell::new(stop),
    };
    let out = run(&mut c, graph);
    match out {
        Err(Uncertified::Stopped) => Err(Uncertified::Stopped),
        Err(_) if c.halt().is_err() => Err(Uncertified::Stopped),
        other => other,
    }
}

fn class_error(vertex: usize, detail: impl Into<String>) -> Uncertified {
    Uncertified::Class {
        vertex,
        detail: format!("shifting the VIEW's dropped prefix: {}", detail.into()),
    }
}

/// The generated successors of `state`, every action's, in order.
fn generated(model: &Model, state: &[Value]) -> Result<Vec<Generated>, Uncertified> {
    let s0: dive_eval::next::StateVals = state.iter().cloned().map(Some).collect::<Vec<_>>().into();
    let mut out = Vec::new();
    for (i, action) in model.actions.iter().enumerate() {
        let mut states = Vec::new();
        let mut incomplete = false;
        model
            .evaluator
            .next_states(action, &s0, 0, &mut |s: &Successor<'_>| {
                if let Some(t) = s.state.iter().cloned().collect::<Option<Vec<Value>>>() {
                    states.push(t);
                    Flow::Continue
                } else {
                    incomplete = true;
                    Flow::Stop
                }
            })
            .map_err(|e| unread(&e.error))?;
        if incomplete {
            return Err(Uncertified::Read(
                "a successor with an unassigned variable".into(),
            ));
        }
        for t in states {
            let in_model = concrete_in_model(model, Some(state), &t)?;
            out.push(Generated {
                action: i,
                state: t,
                in_model,
            });
        }
    }
    Ok(out)
}

fn concrete_in_model(
    model: &Model,
    s0: Option<&[Value]>,
    s1: &[Value],
) -> Result<bool, Uncertified> {
    let holds = |pred: &dive_model::Pred, st: &St| match model.evaluator.eval_scoped(
        &pred.scope,
        pred.expr,
        st,
    ) {
        Ok(Value::Bool(b)) => Ok(b),
        Ok(_) => Err(Uncertified::Read("a constraint is not a Boolean".into())),
        Err(e) => Err(unread(&e)),
    };
    let st = St::state(s1.iter().cloned().map(Some).collect());
    for c in &model.constraints {
        if !holds(&c.pred, &st)? {
            return Ok(false);
        }
    }
    if let Some(s0) = s0 {
        let st = St::action(
            s0.iter().cloned().map(Some).collect(),
            s1.iter().cloned().map(Some).collect(),
        );
        for c in &model.action_constraints {
            if !holds(&c.pred, &st)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn letters(state: &[Value], var: usize, alphabet: &mut Vec<Value>) {
    for (_, log) in state.get(var).and_then(logs).unwrap_or_default() {
        for x in log {
            if !alphabet.contains(&x) {
                alphabet.push(x);
            }
        }
    }
}

/// The initial states in the model.
fn initial_states(c: &Certifier<'_>) -> Result<Vec<Vec<Value>>, Uncertified> {
    let mut states = Vec::new();
    let mut incomplete = false;
    let mut halted = false;
    c.model
        .evaluator
        .init_states(&c.model.init_actions, &mut |s: &Successor<'_>| {
            if states.len().is_multiple_of(256) && (c.stop.borrow_mut())() {
                halted = true;
                return Flow::Stop;
            }
            if let Some(t) = s.state.iter().cloned().collect::<Option<Vec<Value>>>() {
                states.push(t);
                Flow::Continue
            } else {
                incomplete = true;
                Flow::Stop
            }
        })
        .map_err(|e| unread(&e.error))?;
    if halted {
        return Err(Uncertified::Stopped);
    }
    if incomplete {
        return Err(Uncertified::Read(
            "an initial state with an unassigned variable".into(),
        ));
    }
    let mut out = Vec::new();
    for s in states {
        if concrete_in_model(c.model, None, &s)? {
            out.push(s);
        }
    }
    Ok(out)
}

#[allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "the passes of one certificate, in the masked certificate's names"
)]
fn run(c: &mut Certifier<'_>, graph: &mut dyn Quotient) -> Result<Shifted, Uncertified> {
    let model = c.model;
    // Pass 1: the representatives, Core's successors checked against the
    // generated ones and the merge (obligation 1), and the alphabet.
    let mut reps: Vec<Vec<Value>> = Vec::new();
    let mut v = 0;
    while v < graph.vertices() {
        c.halt()?;
        reps.push(graph.representative(v).map_err(Uncertified::Read)?);
        v += 1;
    }
    let candidates: Vec<usize> = (0..model.ir.vars().len())
        .filter(|var| reps.iter().all(|r| r.get(*var).and_then(logs).is_some()))
        .collect();
    let [var] = candidates[..] else {
        return Err(class_error(
            0,
            "the VIEW's classes are not those of one function of sequences",
        ));
    };
    let mut alphabet = Vec::new();
    let mut reduced = Vec::with_capacity(reps.len());
    for (v, a) in reps.iter().enumerate() {
        letters(a, var, &mut alphabet);
        reduced.push(reduce(model, a, var).map_err(|e| class_error(v, e))?.1);
    }
    let mut v = 0;
    while v < graph.vertices() {
        c.halt()?;
        if v >= reps.len() {
            // A quotient that finds classes as it is read.
            let a = graph.representative(v).map_err(Uncertified::Read)?;
            letters(&a, var, &mut alphabet);
            reduced.push(reduce(model, &a, var).map_err(|e| class_error(v, e))?.1);
            reps.push(a);
        }
        let originals = graph.successors(v).map_err(Uncertified::Read)?;
        let mine = generated(model, &reps[v])?;
        let inside: Vec<&Generated> = mine.iter().filter(|g| g.in_model).collect();
        if inside.len() != originals.len() {
            return Err(class_error(
                v,
                format!(
                    "the representative has {} successors in the model, Core's graph {}",
                    inside.len(),
                    originals.len()
                ),
            ));
        }
        for g in &mine {
            letters(&g.state, var, &mut alphabet);
        }
        let mut used = vec![false; inside.len()];
        for o in &originals {
            let found = inside.iter().enumerate().position(|(j, g)| {
                !used[j] && o.action.is_none_or(|a| a == g.action) && g.state == o.state
            });
            let Some(j) = found else {
                return Err(class_error(
                    v,
                    "a successor in Core's graph is not a generated successor",
                ));
            };
            used[j] = true;
            while reduced.len() <= o.target && reduced.len() < graph.vertices() {
                let w = reduced.len();
                let a = graph.representative(w).map_err(Uncertified::Read)?;
                letters(&a, var, &mut alphabet);
                reduced.push(reduce(model, &a, var).map_err(|e| class_error(w, e))?.1);
                reps.push(a);
            }
            let target = reduced
                .get(o.target)
                .ok_or_else(|| Uncertified::Read("a class out of range".into()))?;
            let (_, red) = reduce(model, &o.state, var).map_err(|e| class_error(v, e))?;
            if red != *target {
                return Err(class_error(
                    v,
                    "a successor joins a class whose representative differs from it beyond the dropped prefix",
                ));
            }
        }
        v += 1;
    }
    // The initial merge.
    let view = |state: &[Value]| -> Result<Value, Uncertified> {
        let st = St::state(state.iter().cloned().map(Some).collect());
        model
            .evaluator
            .eval_scoped(&c.view.scope, c.view.expr, &st)
            .map_err(|e| unread(&e))
    };
    let roots = graph.roots();
    let mut root_views = Vec::with_capacity(roots.len());
    for &r in &roots {
        root_views.push((view(&reps[r])?, r));
    }
    for s in initial_states(c)? {
        c.halt()?;
        letters(&s, var, &mut alphabet);
        let key = view(&s)?;
        let Some(&(_, r)) = root_views.iter().find(|(k, _)| *k == key) else {
            return Err(Uncertified::Read(
                "an initial state outside every initial VIEW class".into(),
            ));
        };
        let (_, red) = reduce(model, &s, var).map_err(|e| class_error(r, e))?;
        if red != reduced[r] {
            return Err(class_error(
                r,
                "two initial states of one VIEW class differ beyond the dropped prefix",
            ));
        }
    }

    // Pass 2: obligations 2 and 3 over every prefix.
    c.session = model.evaluator.shift_session(alphabet);
    let session = &c.session;
    for (v, a) in reps.iter().enumerate() {
        c.halt()?;
        let (prefix, red) = reduce(model, a, var).map_err(|e| class_error(v, e))?;
        let m = session
            .shift(&red, var)
            .map_err(|e| c.failed(v, &Fail::Eval(e)))?;
        for atom in c.atoms.iter().filter(|a| a.kind == AtomKind::State) {
            c.state_atom(atom, &m).map_err(|f| c.failed(v, &f))?;
        }
        if roots.contains(&v) {
            for atom in &c.initial {
                c.state_atom(atom, &m).map_err(|f| c.failed(v, &f))?;
            }
        }
        let mut derived: Vec<(usize, Vec<Value>, bool, Masked)> = Vec::new();
        for (i, action) in model.actions.iter().enumerate() {
            c.halt()?;
            let next = session
                .successors(&action.scope(), action.expr(), &m)
                .map_err(|f| c.failed(v, &f))?;
            for t in next {
                let concrete = session
                    .unshift(&m, &t, var)
                    .ok_or_else(|| class_error(v, "a step changes the prefix the VIEW drops"))?;
                let inside = c.in_model(&m, &t).map_err(|f| c.failed(v, &f))?;
                if inside {
                    c.step_atoms(&m, &t).map_err(|f| c.failed(v, &f))?;
                } else {
                    c.outside_atoms(&m, &t).map_err(|f| c.failed(v, &f))?;
                }
                derived.push((i, concrete, inside, t));
            }
        }
        c.step_atoms(&m, &m).map_err(|f| c.failed(v, &f))?;
        // The derived successors are the generated ones, shifted by `c`.
        let mine = generated(model, a)?;
        if mine.len() != derived.len() {
            return Err(class_error(
                v,
                format!(
                    "the representative has {} successors, its shifted class {}",
                    mine.len(),
                    derived.len()
                ),
            ));
        }
        let mut used = vec![false; derived.len()];
        for g in &mine {
            let found = derived
                .iter()
                .enumerate()
                .position(|(j, (action, t, inside, _))| {
                    !used[j]
                        && *action == g.action
                        && *inside == g.in_model
                        && prepend(model, t, var, &prefix).is_ok_and(|s| s == g.state)
                });
            let Some(j) = found else {
                return Err(class_error(
                    v,
                    "a successor of the representative is not one of its shifted class's",
                ));
            };
            used[j] = true;
        }
    }
    Ok(Shifted { var })
}

/// The class representatives' prefix and reduced state, for building a
/// witness ([`lift`]).
///
/// # Errors
/// The variable is not a function of sequences.
pub fn split(
    model: &Model,
    state: &[Value],
    shifted: Shifted,
) -> Result<(Vec<Value>, Vec<Value>), String> {
    reduce(model, state, shifted.var)
}

/// A concrete behavior for a lasso Core found on the quotient.
#[derive(Clone, Debug, PartialEq)]
pub struct Lifted {
    /// The states `x_0 … x_n`.
    pub states: Vec<Vec<Value>>,
    /// The loop start `k`.
    pub back_to: usize,
    /// The sequence each pass inserts after the loop's common prefix.
    pub prefix: Vec<Value>,
}

/// Lifts Core's lasso to a concrete behavior: `steps[j]` is the original
/// successor Core labeled the `j`-th edge with (`None` for a stutter), from
/// the representative of the class the word is in. The word starts at an
/// initial state that is its class's representative, `x_{j+1} =
/// σ_{q_j}(red(steps[j]))` with `q_j = cp(x_j)` minus the class
/// representative's prefix, and the loop closes at `back_to` once the last
/// state's successor reduces to `x_{back_to}`'s `red`.
///
/// # Errors
/// A step whose state does not reduce as the certificate proved.
pub fn lift(
    model: &Model,
    shifted: Shifted,
    start: &[Value],
    steps: &[(Vec<Value>, Option<Vec<Value>>)],
    back_to: usize,
) -> Result<Lifted, String> {
    let var = shifted.var;
    let mut states = vec![start.to_vec()];
    let mut x = start.to_vec();
    // `steps[j]` is (representative of x_j's class, its original successor).
    for (rep, step) in steps {
        let (rep_prefix, rep_red) = reduce(model, rep, var)?;
        let (x_prefix, x_red) = reduce(model, &x, var)?;
        if x_red != rep_red {
            return Err("a word state is not in its class's shifted family".into());
        }
        let next = match step {
            None => x.clone(),
            Some(t) => {
                let (t_prefix, t_red) = reduce(model, t, var)?;
                // `t = σ_{t_prefix}(t_red)` and the step from the
                // representative is `σ_{rep_prefix}` of the shifted step,
                // so the same step from `x` is `σ_{x_prefix}` of it.
                let rest = t_prefix
                    .strip_prefix(rep_prefix.as_slice())
                    .ok_or("an original step changes the representative's common prefix")?;
                let mut p = x_prefix.clone();
                p.extend_from_slice(rest);
                prepend(model, &t_red, var, &p)?
            }
        };
        states.push(next.clone());
        x = next;
    }
    // `x` is x_{n+1}: `σ_{q w}(u_k)`.
    let closing = states.pop().ok_or("an empty word")?;
    let (close_prefix, close_red) = reduce(model, &closing, var)?;
    let back = states
        .get(back_to)
        .ok_or("the loop start is past the word")?;
    let (_, back_red) = reduce(model, back, var)?;
    if close_red != back_red {
        return Err("the lasso's last step does not reach its loop start's class".into());
    }
    // q: the loop's common prefix; the closing is σ_{q w}(u_k).
    let mut q: Option<Vec<Value>> = None;
    for s in &states[back_to..] {
        let (p, _) = reduce(model, s, var)?;
        q = Some(match q {
            None => p,
            Some(q) => q
                .into_iter()
                .zip(&p)
                .take_while(|(a, b)| a == *b)
                .map(|(a, _)| a)
                .collect(),
        });
    }
    let q = q.unwrap_or_default();
    // The loop's states share `q` as a common prefix only if each starts
    // with it: true, as `q` is a prefix of every one's `cp`. Each u_j keeps
    // the rest of its own cp, so x_{back_to}'s is `q \o b`.
    let (back_prefix, _) = reduce(model, back, var)?;
    let b = &back_prefix[q.len()..];
    let w_and_b = close_prefix
        .strip_prefix(q.as_slice())
        .ok_or("the closing state does not extend the loop's common prefix")?;
    let w = w_and_b
        .strip_suffix(b)
        .ok_or("the closing state's prefix does not end with the loop start's")?;
    Ok(Lifted {
        states,
        back_to,
        prefix: w.to_vec(),
    })
}
