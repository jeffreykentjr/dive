//! Loops that close on a `VIEW` (`"closure": "view"`, issue #1695).
//!
//! With a `VIEW`, a checker identifies states by their view: a lasso's last
//! state steps to a state `t` that only has the *view* of the state the loop
//! goes back to. Such a word is a real behavior only if the loop can be
//! repeated forever from `t`, with the same truth for every temporal atom the
//! properties read. [`Cycle::prove`] shows this independently of the checker
//! that produced the word:
//!
//! 1. *Masks.* For each loop state `c_i`, the scalar parts the `VIEW` does
//!    not read are hidden ([`dive_eval::hidden`]), the masked state `m_i`.
//! 2. *Steps.* For each loop step `c_i -> c_(i+1)` (the last one to `t`),
//!    the next-state relation has a masked successor `s_i` of `m_i`, decided without the
//!    hidden data, inside the state and action constraints, that matches the
//!    concrete successor. Its known parts outside the next mask (for the last
//!    step, the mask of the loop target `c_b`) equal the next loop state's,
//!    and it hides nothing outside that mask.
//! 3. *Atoms.* Each temporal atom the validator evaluates at a loop position
//!    is also decided on `(m_i, s_i)`, and equal to its concrete value
//!    ([`Cycle::step`], [`Cycle::state`], [`Cycle::enabled`],
//!    [`Cycle::stutters`]).
//!
//! By induction, every state agreeing with `c_i` outside its mask has a
//! successor agreeing with `c_(i+1)` outside its mask (with `c_b` after the
//! last position), and every atom has the same truth at both. `t` agrees with
//! `c_b` that way (step 2), so the loop repeats forever from `t`, and the
//! word's temporal truth, evaluated with the last step going to `t`, is the
//! truth on that behavior.

use dive_eval::Scope;
use dive_eval::hidden::{Abs, Fail, Masked, Session};
use dive_ir::ExprId;
use dive_model::Model;
use dive_value::Value;

use crate::State;
use crate::temporal::TemporalError;

/// A loop proved to repeat from its `VIEW` closing successor.
pub(crate) struct Cycle {
    session: Session,
    back: usize,
    /// `m_i` for each loop position, from `back`.
    masked: Vec<Masked>,
    /// `s_i`: the masked successor matching the step from each loop position.
    succ: Vec<Masked>,
}

type Mask = Vec<(usize, Vec<Value>)>;

impl Cycle {
    /// Proves steps 1 and 2 for the loop `states[back..]` closing at
    /// `closing`; the atoms are checked as the validator reads them.
    ///
    /// # Errors
    /// Why the loop is not shown to repeat, as an unsupported word.
    pub(crate) fn prove(
        model: &Model,
        states: &[State],
        back: usize,
        closing: &State,
    ) -> Result<Self, TemporalError> {
        let Some(view) = &model.view else {
            return Err(open("a VIEW closure needs a VIEW"));
        };
        let session = model.evaluator.hidden_session();
        let concrete = |s: &State| -> Result<Vec<Value>, TemporalError> {
            s.iter()
                .cloned()
                .collect::<Option<Vec<Value>>>()
                .ok_or_else(|| open("a state does not assign every variable"))
        };
        let cycle: Vec<Vec<Value>> = states[back..]
            .iter()
            .map(concrete)
            .collect::<Result<_, _>>()?;
        let closing = concrete(closing)?;
        let mut masks = Vec::with_capacity(cycle.len());
        let mut masked = Vec::with_capacity(cycle.len());
        for c in &cycle {
            let mask = mask(&session, &view.pred, c).map_err(TemporalError::from)?;
            masked.push(session.mask(c, &mask).map_err(TemporalError::from)?);
            masks.push(mask);
        }
        let mut succ = Vec::with_capacity(cycle.len());
        for i in 0..cycle.len() {
            let (next, next_mask, next_rep) = if i + 1 < cycle.len() {
                (&cycle[i + 1], &masks[i + 1], &cycle[i + 1])
            } else {
                (&closing, &masks[0], &cycle[0])
            };
            let s = step(model, &session, &masked[i], next, back + i)?;
            lands(model, &s, next_mask, next_rep, back + i)?;
            succ.push(s);
        }
        Ok(Self {
            session,
            back,
            masked,
            succ,
        })
    }

    fn at(&self, i: usize) -> Option<(&Masked, &Masked)> {
        let k = i.checked_sub(self.back)?;
        Some((self.masked.get(k)?, self.succ.get(k)?))
    }

    /// Step 3 for an atom evaluated on the step from position `i`, whose
    /// concrete truth is `truth`.
    pub(crate) fn step(
        &self,
        model: &Model,
        i: usize,
        scope: &Scope,
        expr: ExprId,
        truth: bool,
    ) -> Result<(), TemporalError> {
        let Some((m, s)) = self.at(i) else {
            return Ok(());
        };
        let value = self
            .session
            .eval(scope, expr, m, Some(s))
            .map_err(|f| undecided(model, &f))?;
        agree(model, &value, expr, truth)
    }

    /// Step 3 for `ENABLED`, with `sub` for `ENABLED <<A>>_sub`.
    pub(crate) fn enabled(
        &self,
        model: &Model,
        i: usize,
        scope: &Scope,
        action: ExprId,
        sub: Option<ExprId>,
        truth: bool,
    ) -> Result<(), TemporalError> {
        let Some((m, _)) = self.at(i) else {
            return Ok(());
        };
        let value = self
            .session
            .enabled(scope, action, sub, m)
            .map_err(|f| undecided(model, &f))?;
        agree(model, &Abs::Known(Value::Bool(value)), action, truth)
    }

    /// Whether `action` is known to be `value` on the masked step from
    /// position `i`. Outside the loop, or when the masked value depends on
    /// dropped data or fails, it is not.
    pub(crate) fn decides(&self, i: usize, scope: &Scope, action: ExprId, value: bool) -> bool {
        let Some((m, s)) = self.at(i) else {
            return false;
        };
        matches!(
            self.session.eval(scope, action, m, Some(s)),
            Ok(Abs::Known(Value::Bool(b))) if b == value
        )
    }

    /// Step 3 for a stuttering test: whether `sub` is unchanged by the step
    /// from position `i`.
    pub(crate) fn stutters(
        &self,
        model: &Model,
        i: usize,
        scope: &Scope,
        sub: ExprId,
        same: bool,
    ) -> Result<(), TemporalError> {
        let Some((from, to)) = self.at(i) else {
            return Ok(());
        };
        let decided = (|| {
            let before = self.session.eval(scope, sub, from, None)?;
            let after = self.session.eval(scope, sub, to, None)?;
            self.session.equal(&before, &after)
        })()
        .map_err(|f| undecided(model, &f))?;
        match decided {
            Some(d) if d == same => Ok(()),
            Some(_) => Err(TemporalError::Invalid(
                "a step's subscript differs between the loop and its VIEW closure".into(),
            )),
            None => Err(TemporalError::Unsupported(format!(
                "the loop closes on the VIEW, and the subscript at {} reads data the VIEW drops",
                model.evaluator.location(sub)
            ))),
        }
    }
}

/// The scalar parts of `state` the VIEW does not read: whole variables and
/// subtrees first, then their parts.
///
/// Hiding fewer parts never makes the proof unsound, only stricter (step 2
/// then needs more parts to agree), so the search may stop early. It stops
/// descending into a subtree whose hidden leaves all reach the VIEW's value,
/// and it tests a function's arguments in halves, so a VIEW that reads a large
/// function whole costs a few evaluations, not one per leaf.
fn mask(
    session: &Session,
    view: &dive_model::Pred,
    state: &[Value],
) -> Result<Mask, dive_eval::EvalError> {
    search(session, &evaluate(session, view), state).map(|(paths, _)| paths)
}

/// The `VIEW` of a masked state.
type View<'a> = dyn Fn(&Masked) -> Result<Abs, Fail> + 'a;

fn evaluate<'a>(
    session: &'a Session,
    view: &'a dive_model::Pred,
) -> impl Fn(&Masked) -> Result<Abs, Fail> + 'a {
    move |m| session.eval(&view.scope, view.expr, m, None)
}

/// [`mask`], with the number of `VIEW` evaluations it took.
fn search(
    session: &Session,
    view: &View<'_>,
    state: &[Value],
) -> Result<(Mask, usize), dive_eval::EvalError> {
    let mut search = Search {
        session,
        view,
        state,
        paths: Vec::new(),
        tries: 0,
    };
    for (var, value) in state.iter().enumerate() {
        search.subtree(var, &mut Vec::new(), value)?;
    }
    Ok((search.paths, search.tries))
}

/// The hidden parts found so far, and the number of `VIEW` evaluations.
struct Search<'a> {
    session: &'a Session,
    view: &'a View<'a>,
    state: &'a [Value],
    paths: Mask,
    tries: usize,
}

/// What hiding a group of leaves does to the `VIEW`.
enum Hidden {
    /// The `VIEW` stays known: the leaves stay hidden.
    Kept,
    /// Every hidden leaf reaches the `VIEW`'s value: none of them can be
    /// hidden.
    Read,
    /// Some of the leaves may still be hidden alone.
    Mixed,
}

impl Search<'_> {
    /// Hides the leaves at `group` of `var` if the `VIEW` stays known.
    fn try_hide(
        &mut self,
        var: usize,
        group: Vec<Vec<Value>>,
    ) -> Result<Hidden, dive_eval::EvalError> {
        if group.is_empty() {
            return Ok(Hidden::Kept);
        }
        let before = self.paths.len();
        self.paths.extend(group.into_iter().map(|p| (var, p)));
        self.tries += 1;
        let m = self.session.mask(self.state, &self.paths)?;
        let outcome = match (self.view)(&m) {
            Ok(Abs::Known(_)) => return Ok(Hidden::Kept),
            Ok(value) if self.reaches_all(&value, before) => Hidden::Read,
            Err(Fail::Eval(error)) if error.class() == dive_eval::ErrorClass::Bug => {
                return Err(error);
            }
            _ => Hidden::Mixed,
        };
        self.paths.truncate(before);
        Ok(outcome)
    }

    /// Whether every leaf hidden from `self.paths[from..]` is copied into
    /// `value` as it is. Such a leaf stays in the value when it alone is
    /// hidden, since every decision read known data. A leaf the value repeats
    /// counts once, and a leaf that only feeds an operator does not count.
    fn reaches_all(&self, value: &Abs, from: usize) -> bool {
        #[allow(
            clippy::mutable_key_type,
            reason = "a value's hash cache is its only interior mutability and never changes its hash"
        )]
        let reached: std::collections::HashSet<(usize, Vec<Value>)> =
            value.copied_leaves().into_iter().collect();
        self.paths[from..].iter().all(|leaf| reached.contains(leaf))
    }

    /// Hides `value`, at `at` in `var`, whole or in parts.
    fn subtree(
        &mut self,
        var: usize,
        at: &mut Vec<Value>,
        value: &Value,
    ) -> Result<(), dive_eval::EvalError> {
        let mut leaves = Vec::new();
        scalars(value, at, &mut leaves);
        if !matches!(self.try_hide(var, leaves)?, Hidden::Mixed) {
            return Ok(());
        }
        if let Value::Fcn(f) = value {
            let children: Vec<(Value, Value)> =
                f.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
            self.children(var, at, &children)?;
        }
        Ok(())
    }

    /// Hides the arguments `children` of the function at `at`: together if
    /// the `VIEW` allows it, otherwise each half, down to one argument.
    fn children(
        &mut self,
        var: usize,
        at: &mut Vec<Value>,
        children: &[(Value, Value)],
    ) -> Result<(), dive_eval::EvalError> {
        match children {
            [] => Ok(()),
            [(k, v)] => {
                at.push(k.clone());
                let done = self.subtree(var, at, v);
                at.pop();
                done
            }
            _ => {
                let mut leaves = Vec::new();
                for (k, v) in children {
                    at.push(k.clone());
                    scalars(v, at, &mut leaves);
                    at.pop();
                }
                if !matches!(self.try_hide(var, leaves)?, Hidden::Mixed) {
                    return Ok(());
                }
                let (left, right) = children.split_at(children.len() / 2);
                self.children(var, at, left)?;
                self.children(var, at, right)
            }
        }
    }
}

fn scalars(value: &Value, at: &mut Vec<Value>, out: &mut Vec<Vec<Value>>) {
    match value {
        Value::Fcn(f) => {
            for (k, v) in f.iter() {
                at.push(k);
                scalars(v, at, out);
                at.pop();
            }
        }
        _ => out.push(at.clone()),
    }
}

/// Step 2: a masked successor of `m` inside the constraints that matches
/// the concrete `next`.
fn step(
    model: &Model,
    session: &Session,
    m: &Masked,
    next: &[Value],
    position: usize,
) -> Result<Masked, TemporalError> {
    let fail = |f: &Fail| {
        failed(
            f,
            format!(
                "the loop closes on the VIEW, and at state {}: {}",
                position + 1,
                located(model, f)
            ),
        )
    };
    // The next-state relation itself: a trace session binds predicates only,
    // without the checker's split actions.
    let Some(relation) = &model.next else {
        return Err(open(
            "the loop closes on the VIEW, but the model has no next-state relation",
        ));
    };
    let successors = session
        .successors(&relation.scope, relation.expr, m)
        .map_err(|f| fail(&f))?;
    for s in successors {
        if !covers(model, &s, next).map_err(TemporalError::from)? {
            continue;
        }
        if in_model(session, model, m, &s).map_err(|f| fail(&f))? {
            return Ok(s);
        }
    }
    Err(open(format!(
        "the loop closes on the VIEW, and the step from state {} is not one of its successors with the data the VIEW drops hidden",
        position + 1
    )))
}

/// Step 2: `s` agrees with `rep` outside `mask` and hides nothing outside it.
fn lands(
    model: &Model,
    s: &Masked,
    mask: &Mask,
    rep: &[Value],
    position: usize,
) -> Result<(), TemporalError> {
    let ev = &model.evaluator;
    let ctx = ev.options().ctx;
    let name = |var: usize| {
        let ir = &model.ir;
        ir.vars()
            .get(var)
            .map_or_else(|| format!("variable {var}"), |d| ir.decl(*d).name.clone())
    };
    for (var, (a, r)) in s.iter().zip(rep).enumerate() {
        let Some(a) = a else {
            return Err(open("a loop successor with an unassigned variable"));
        };
        let mut a = a.clone();
        for (_, p) in mask.iter().filter(|(w, _)| *w == var) {
            a = a.hide(p, ctx).map_err(TemporalError::from)?;
        }
        if !a.covers(r, ev).map_err(TemporalError::from)? {
            return Err(open(format!(
                "the loop closes on the VIEW, and the step from state {} sets `{}` in a way that depends on data the VIEW drops",
                position + 1,
                name(var)
            )));
        }
        for q in a.hidden_paths() {
            if !mask.iter().any(|(w, p)| *w == var && q.starts_with(p)) {
                return Err(open(format!(
                    "the loop closes on the VIEW, and the step from state {} copies data the VIEW drops into a part of `{}` the VIEW keeps",
                    position + 1,
                    name(var)
                )));
            }
        }
    }
    Ok(())
}

fn covers(model: &Model, s: &Masked, state: &[Value]) -> Result<bool, dive_eval::EvalError> {
    if s.len() != state.len() {
        return Ok(false);
    }
    for (a, v) in s.iter().zip(state) {
        match a {
            Some(a) if a.covers(v, &model.evaluator)? => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn in_model(session: &Session, model: &Model, m: &Masked, s: &Masked) -> Result<bool, Fail> {
    for c in &model.constraints {
        if !truth(
            &session.eval(&c.pred.scope, c.pred.expr, s, None)?,
            c.pred.expr,
        )? {
            return Ok(false);
        }
    }
    for c in &model.action_constraints {
        if !truth(
            &session.eval(&c.pred.scope, c.pred.expr, m, Some(s))?,
            c.pred.expr,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn truth(a: &Abs, expr: ExprId) -> Result<bool, Fail> {
    match a {
        Abs::Known(Value::Bool(b)) => Ok(*b),
        Abs::Known(_) => Err(Fail::Unsupported {
            expr,
            what: "a predicate that is not a Boolean",
        }),
        _ => Err(Fail::Undecided {
            expr,
            what: "a predicate",
        }),
    }
}

fn agree(model: &Model, value: &Abs, expr: ExprId, truth: bool) -> Result<(), TemporalError> {
    match value {
        Abs::Known(Value::Bool(b)) if *b == truth => Ok(()),
        Abs::Known(Value::Bool(_)) => Err(TemporalError::Invalid(format!(
            "the temporal atom at {} differs between the loop and its VIEW closure",
            model.evaluator.location(expr)
        ))),
        _ => Err(TemporalError::Unsupported(format!(
            "the loop closes on the VIEW, and the temporal atom at {} reads data the VIEW drops",
            model.evaluator.location(expr)
        ))),
    }
}

fn located(model: &Model, f: &Fail) -> String {
    match f {
        Fail::Undecided { expr, what } => format!(
            "{what} at {} reads data the VIEW drops",
            model.evaluator.location(*expr)
        ),
        Fail::Unsupported { expr, what } => format!(
            "{what} at {} is not evaluated over data the VIEW drops",
            model.evaluator.location(*expr)
        ),
        Fail::Eval(e) => format!("evaluating with the data the VIEW drops hidden: {e}"),
    }
}

fn undecided(model: &Model, f: &Fail) -> TemporalError {
    failed(
        f,
        format!("the loop closes on the VIEW, and {}", located(model, f)),
    )
}

fn open(why: impl Into<String>) -> TemporalError {
    TemporalError::Unsupported(why.into())
}

/// `f`, worded as `text`: open, or a bug the evaluator reports in itself.
fn failed(f: &Fail, text: String) -> TemporalError {
    match f {
        Fail::Eval(error) if error.class() == dive_eval::ErrorClass::Bug => {
            TemporalError::Fault(text)
        }
        _ => open(text),
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::expect_used, reason = "test fixtures")]

    use std::sync::Arc;

    use dive_value::Value;

    const N: i64 = 256;

    /// One fixture directory per model: tests run on threads of one process.
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    /// The model of `view` over `x`, a counter `h` the VIEW drops and a
    /// function `f` of `N` arguments.
    fn model(view: &str) -> dive_model::Model {
        let module = format!(
            "---- MODULE ViewMask ----
EXTENDS Integers
VARIABLES x, h, f
vars == <<x, h, f>>
Init == x = 0 /\\ h = 0 /\\ f = [i \\in 1..{N} |-> 0]
Next == x' = 1 - x /\\ h' = (h + 1) % 3 /\\ f' = f
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
View == {view}
Never == []<>(x = 2)
====
"
        );
        let dir = std::env::temp_dir().join(format!(
            "dive-trace-view-mask-{}-{}",
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).expect("temp dir");
        let file = dir.join("ViewMask.tla");
        std::fs::write(&file, module).expect("module");
        let analysis =
            dive_sema::analyze_file(&file, &dive_sema::Options::default()).expect("parse");
        assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
        let config = dive_config::parse("SPECIFICATION Spec\nVIEW View\nPROPERTY Never\n")
            .into_config()
            .expect("config");
        let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
        let _ = std::fs::remove_dir_all(&dir);
        dive_model::bind(ir, &config, &dive_model::BindOptions::dive()).expect("model")
    }

    /// A bug that the evaluator reports in itself while a leaf is hidden ends
    /// the search. It does not count as a leaf that the `VIEW` reads (#2566).
    #[test]
    fn a_bug_in_the_view_ends_the_search() {
        let model = model("x");
        let session = model.evaluator.hidden_session();
        let state = vec![Value::from(0); 3];
        for (error, stops) in [
            (dive_eval::EvalError::bug("planted"), true),
            (dive_eval::EvalError::general("planted"), false),
        ] {
            let view = |_: &super::Masked| Err(super::Fail::Eval(error.clone()));
            let found = super::search(&session, &view, &state);
            assert_eq!(found.is_err(), stops, "{error}");
            if let Err(found) = found {
                assert_eq!(found.class(), dive_eval::ErrorClass::Bug);
            }
        }
    }

    /// The paths hidden in the initial state, by variable name, and the
    /// number of VIEW evaluations.
    fn hidden(view: &str) -> (Vec<(String, usize)>, usize) {
        let model = model(view);
        let ctx = model.evaluator.options().ctx;
        let names = crate::variables(&model);
        let f = Value::fcn(
            (1..=N).map(|i| (Value::from(i), Value::from(0))).collect(),
            ctx,
        )
        .expect("function");
        let state: Vec<Value> = names
            .iter()
            .map(|n| if n == "f" { f.clone() } else { Value::from(0) })
            .collect();
        let session = model.evaluator.hidden_session();
        let view = &model.view.as_ref().expect("VIEW").pred;
        let (paths, tries) =
            super::search(&session, &super::evaluate(&session, view), &state).expect("mask");
        let mut by_var: Vec<(String, usize)> = Vec::new();
        for (var, _) in paths {
            let name = names[var].clone();
            match by_var.iter_mut().find(|(n, _)| *n == name) {
                Some((_, count)) => *count += 1,
                None => by_var.push((name, 1)),
            }
        }
        (by_var, tries)
    }

    #[test]
    fn a_view_that_reads_a_function_whole_takes_a_few_evaluations() {
        let (paths, tries) = hidden("<<x, f>>");
        assert_eq!(paths, vec![("h".to_owned(), 1)]);
        // One per variable, and one for f's arguments together: not one per
        // argument.
        assert!(tries <= 4, "{tries} VIEW evaluations");
    }

    #[test]
    fn a_view_that_reads_one_argument_hides_the_others_in_halves() {
        let (paths, tries) = hidden("<<x, f[1]>>");
        let n = usize::try_from(N).expect("small");
        assert_eq!(paths, vec![("h".to_owned(), 1), ("f".to_owned(), n - 1)]);
        // About two per halving of f's arguments.
        assert!(tries <= 3 + 2 * 9, "{tries} VIEW evaluations");
    }

    #[test]
    fn a_view_that_repeats_one_argument_still_hides_the_others() {
        // The VIEW's value has two hidden positions for f[1] alone: that is
        // one leaf read, not two, so f's other arguments are still hidden.
        for view in ["<<x, f[1], f[1]>>", "[p |-> x, q |-> f[1], r |-> f[1]]"] {
            let (paths, tries) = hidden(view);
            let n = usize::try_from(N).expect("small");
            assert_eq!(
                paths,
                vec![("h".to_owned(), 1), ("f".to_owned(), n - 1)],
                "{view}"
            );
            assert!(tries <= 3 + 2 * 9, "{view}: {tries} VIEW evaluations");
        }
    }
}
