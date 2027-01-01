//! The test of the choices a `SYMMETRY` reduction relies on.
//!
//! The binder shows that `Init`, `Next` and the checks stay the same when the
//! declared permutations rename the model values, apart from the choices they
//! make: a `CHOOSE` takes the first witness in canonical order, and a few
//! library operators read a value's order or name. Such an evaluation follows
//! the renaming when its result does not depend on that order. The search
//! evaluates one state of each class. If a choice depends on the order in a
//! state left out, it does in the kept one as well, so testing the evaluations
//! that take place is enough.
//!
//! An evaluation that stops early over elements in canonical order is a choice
//! too. `\E p \in P : F(p)` is TRUE at its first witness, and an element after
//! it may have no value. In a renamed state that element can come first, and
//! the evaluation fails. So where the order of the elements can move, those
//! after the one that decided are tried as well ([`Machine::attempt`]).
//!
//! A dependence ends the evaluation with a refusal that starts with
//! [`PERMUTED_ORDER`], and is recorded on the store
//! ([`crate::Store::order_of_permuted_used`]), as some evaluations discard an
//! error. The caller then checks without the reduction.

use dive_ir::StdOp;
use dive_ir::std_op::Renaming;

use super::Machine;
use super::work::ChoiceCursor;
use crate::node::Kind;
use crate::plan::{Bind, Check, Code, Node, P, Quant};
use crate::symmetry::Symmetry;
use crate::{Error, ErrorKind, Handle, Heap};

/// The start of the refusal of an evaluation whose result depends on the
/// order or the names of the values the run's `SYMMETRY` permutes. What
/// depends on them follows.
pub const PERMUTED_ORDER: &str =
    "SYMMETRY of a model that depends on the order of the permuted values: ";

/// How deep a value is searched for permuted model values; one that nests
/// deeper is taken to hold some.
const DEPTH: u8 = 64;

/// Whether `h` may hold one of the model values `ids`. A lazy function or
/// filter is taken to.
fn holds(heap: &Heap, ids: &std::collections::HashSet<u32>, h: Handle, depth: u8) -> bool {
    if let Some(id) = h.as_model_id() {
        return ids.contains(&id);
    }
    if !h.is_compound() {
        return false;
    }
    if depth == DEPTH {
        return true;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Interval | Kind::BigInt | Kind::BigRange | Kind::Nat | Kind::Int => false,
        Kind::Lambda | Kind::SetPred => true,
        _ => v.data.iter().any(|&c| holds(heap, ids, c, depth + 1)),
    }
}

/// What the element after a choice is.
enum Next {
    /// There is none.
    End,
    /// It does not satisfy the condition.
    Other,
    /// It does; with its field, or itself.
    Witness(Handle, Handle),
}

/// Whether `h` is a number, a string or a Boolean.
fn is_scalar(h: Handle) -> bool {
    !h.is_compound() && h.as_model_id().is_none()
}

/// Whether `p` has a value in every state: it only collects variables and
/// constants.
fn always_has_value(code: &Code, p: P) -> bool {
    match code.nodes.get(p as usize) {
        Some(Node::Const(_) | Node::Var(_)) => true,
        Some(Node::Tuple(items)) => items.iter().all(|&e| always_has_value(code, e)),
        Some(Node::Record(fields)) => fields.iter().all(|&(_, e)| always_has_value(code, e)),
        Some(Node::Scope { body, .. } | Node::Lazy { body, .. } | Node::Memo { body, .. }) => {
            always_has_value(code, *body)
        }
        _ => false,
    }
}

/// Whether `h` may hold a model value that the run's reduction permutes.
pub(crate) fn holds_permuted(heap: &Heap, h: Handle) -> bool {
    heap.store()
        .permuted()
        .is_some_and(|ids| holds(heap, ids, h, 0))
}

/// The refusal for `what`, recorded on the store.
pub(crate) fn refusal(heap: &Heap, what: &str) -> Error {
    heap.store().note_permuted_order();
    Error::unsupported(format!("{PERMUTED_ORDER}{what}"))
}

/// Whether `e` ends the evaluation whatever the order of the values: a stop
/// of the run, a bug, or the refusal of another choice.
pub(crate) fn ends_anyway(e: &Error) -> bool {
    matches!(e.kind(), ErrorKind::Stop | ErrorKind::Internal)
        || e.message().contains(PERMUTED_ORDER)
}

/// What an element after the one that decided does when it fails.
pub(crate) const FAILS_BEHIND: &str = "an expression that fails for some element";

/// Where there are more of them than are tried.
pub(crate) const TOO_MANY_BEHIND: &str = "part of a set too large to list";

/// What a machine held when an element decided an evaluation, to go on from
/// once the elements after it have been tried.
#[derive(Debug)]
pub(crate) struct Decided {
    /// How much had been printed, and what counts towards its limits.
    printed: usize,
    output_used: (usize, usize),
    /// How many warnings had been given.
    warnings: usize,
    /// In a model that prints, the frame and the number of
    /// `Machine::transient_slots`: a `LET` value that a tried element computes
    /// is computed again where the plain evaluation needs it, and prints there.
    frame: Option<(Vec<Handle>, usize)>,
    /// How many more elements may be tried.
    pub(super) left: usize,
}

impl Machine {
    /// Whether this machine tests its choices against a reduction.
    pub(crate) fn tests_permuted(&self) -> bool {
        self.test_permuted && self.heap.store().permuted().is_some()
    }

    /// Whether `h` may hold a model value that the reduction permutes.
    fn holds_permuted(&self, h: Handle) -> bool {
        holds_permuted(&self.heap, h)
    }

    /// Whether an evaluation that stops early must look at what it skips.
    /// The compiler's folding has no reduction to test: what it folds holds
    /// in every state.
    pub(crate) fn looks_behind(&self) -> bool {
        self.fuel == u64::MAX && self.tests_permuted()
    }

    /// [`Self::looks_behind`] for elements in canonical order: a permutation
    /// can only move them when one holds a permuted value.
    pub(crate) fn order_moves(&self, elems: &[Handle]) -> bool {
        self.looks_behind() && elems.iter().any(|&e| self.holds_permuted(e))
    }

    /// [`Self::order_moves`] for the values of the function `f`, which stand
    /// in the order of its domain.
    pub(crate) fn values_move(&self, f: Handle) -> bool {
        self.looks_behind()
            && self.heap.kind(f) == Some(Kind::Fcn)
            && self
                .heap
                .view(f)
                .keys()
                .iter()
                .any(|&k| self.holds_permuted(k))
    }

    /// What the machine holds now that an element has decided.
    pub(crate) fn decided(&self) -> Decided {
        Decided {
            printed: self.printed.len(),
            output_used: self.output_used,
            warnings: self.warnings.len(),
            frame: self
                .heap
                .store()
                .prints()
                .then(|| (self.frame.clone(), self.transient_slots.len())),
            left: self.heap.set_limit.streamed,
        }
    }

    /// Drops what the elements tried since `decided` left behind, where
    /// `reading` was the state of the assumed reading before them.
    ///
    /// # Errors
    /// The refusal when they left something that cannot be taken back.
    fn undo(&mut self, decided: &Decided, reading: crate::eq3::ReadingMark) -> Result<(), Error> {
        self.printed.truncate(decided.printed);
        self.output_used = decided.output_used;
        if let Some((frame, transient)) = &decided.frame {
            for (slot, &value) in self.frame.iter_mut().zip(frame) {
                *slot = value;
            }
            self.transient_slots.truncate(*transient);
        }
        if self.warnings.len() > decided.warnings {
            self.warnings.truncate(decided.warnings);
            return Err(self.permuted_order("an expression that warns for some element"));
        }
        if crate::eq3::reading_mark() != reading {
            return Err(self.permuted_order("a comparison that TLA+ leaves open"));
        }
        Ok(())
    }

    /// Runs `test` for an element after the one that `decided`. The plain
    /// evaluation does not reach that element, so its value and its effects
    /// are dropped. When it fails, a permutation can put it in front.
    ///
    /// The elements tried inside `test` count too. Past the number of elements
    /// that a set is streamed for at once, the reduction is refused.
    ///
    /// # Errors
    /// The refusal, or a stop of the run.
    pub(crate) fn attempt<T>(
        &mut self,
        decided: &mut Decided,
        test: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<(), Error> {
        self.charge(1)?;
        let outer = self.tries;
        let Some(left) = outer.unwrap_or(decided.left).checked_sub(1) else {
            return Err(self.permuted_order(TOO_MANY_BEHIND));
        };
        self.tries = Some(left);
        let reading = crate::eq3::reading_mark();
        let result = test(self);
        decided.left = self.tries.unwrap_or(0);
        self.tries = outer.map(|_| decided.left);
        // A successor for an enclosing `ENABLED` is an answer.
        let found = self.take_found(&result);
        let undone = self.undo(decided, reading);
        match result {
            Err(e) if !found && ends_anyway(&e) => Err(e),
            Err(_) if !found => Err(self.permuted_order(FAILS_BEHIND)),
            _ => undone,
        }
    }

    /// Whether `result` is the stop of an `ENABLED` that has its successor
    /// ([`Machine::found`]), which this takes. Any other stop ends the run.
    pub(crate) fn take_found<T>(&mut self, result: &Result<T, Error>) -> bool {
        matches!(result, Err(e) if e.kind() == ErrorKind::Stop) && std::mem::take(&mut self.found)
    }

    /// [`Self::attempt`] for each of `rest`, the elements after the one that
    /// decided.
    pub(crate) fn try_rest<T>(
        &mut self,
        rest: &[Handle],
        mut test: impl FnMut(&mut Self, Handle) -> Result<T, Error>,
    ) -> Result<(), Error> {
        let mut decided = self.decided();
        for &e in rest {
            self.attempt(&mut decided, |m| test(m, e))?;
        }
        Ok(())
    }

    /// The refusal for `what`. The compiler's bounded folding only leaves
    /// the expression for the search to evaluate, so it records nothing.
    pub(crate) fn permuted_order(&self, what: &str) -> Error {
        if self.fuel == u64::MAX {
            self.heap.store().note_permuted_order();
        }
        Error::unsupported(format!("{PERMUTED_ORDER}{what}"))
    }

    /// `chosen`, the first witness of a `CHOOSE` over `domain`, or its
    /// `field`, once no permutation can make another witness the first with
    /// another result. `rest` holds the elements after it.
    pub(crate) fn settled_choice(
        &mut self,
        code: &Code,
        (bind, body): (&Bind, P),
        (domain, chosen): (Handle, Handle),
        rest: &mut ChoiceCursor,
        field: Option<Handle>,
    ) -> Result<Handle, Error> {
        let result = match field {
            Some(f) => self.select(chosen, f)?,
            None => chosen,
        };
        // Model values come before every other kind of value, so a number,
        // string or Boolean is first only when no model value is a witness.
        if is_scalar(chosen) || !self.holds_permuted(domain) {
            return Ok(result);
        }
        let decided = self.decided();
        let reading = crate::eq3::reading_mark();
        let mut permuted = self.holds_permuted(chosen);
        let mut differs = false;
        loop {
            let before = self.heap.mark();
            let forced = self.thunk_mark();
            // The plain search stops at the choice, so a failure from here
            // on is not the model's. It only leaves the question open.
            let other = match self.next_witness(code, (bind, body), rest, field) {
                Ok(other) => other,
                Err(e) if matches!(e.kind(), ErrorKind::Stop | ErrorKind::Internal) => {
                    return Err(e);
                }
                Err(_) => {
                    return Err(self.permuted_order("a CHOOSE that fails for some element"));
                }
            };
            match other {
                Next::End => break,
                Next::Other => {}
                Next::Witness(e, other) => {
                    permuted |= self.holds_permuted(e);
                    // Every witness is compared with the first one.
                    differs |= field.is_none() || !self.heap.eq(other, result);
                    if permuted && differs {
                        return Err(self.permuted_order("a CHOOSE with several witnesses"));
                    }
                }
            }
            if self.thunks_released(forced) {
                self.heap.rollback(before);
            }
        }
        self.undo(&decided, reading)?;
        Ok(result)
    }

    /// Tries the next element of `rest`.
    fn next_witness(
        &mut self,
        code: &Code,
        (bind, body): (&Bind, P),
        rest: &mut ChoiceCursor,
        field: Option<Handle>,
    ) -> Result<Next, Error> {
        let Some(e) = self.next_choice(rest)? else {
            return Ok(Next::End);
        };
        self.charge(1)?;
        self.bind_one(bind, e)?;
        if !self.eval_bool(code, body)? {
            return Ok(Next::Other);
        }
        let value = field.map_or(Ok(e), |f| self.select(e, f))?;
        Ok(Next::Witness(e, value))
    }

    /// Refuses `chosen`, the first witness in a set too large to list, unless
    /// it comes first under every permutation. The other elements are not
    /// tried: there may be more than the search can visit at each state.
    pub(crate) fn settled_large_choice(&self, chosen: Handle) -> Result<(), Error> {
        if self.tests_permuted() && !is_scalar(chosen) {
            return Err(self.permuted_order("a CHOOSE from a set too large to list"));
        }
        Ok(())
    }

    /// `(CHOOSE x \in S : body).field` at `p`, whose witnesses may differ as
    /// long as they agree on `field`; `None` when `p` is another expression.
    pub(crate) fn chosen_field(
        &mut self,
        code: &Code,
        mut p: P,
        field: Handle,
    ) -> Result<Option<Handle>, Error> {
        let mut resets: Vec<u32> = Vec::new();
        loop {
            match code.nodes.get(p as usize) {
                Some(Node::Scope { reset, body }) => {
                    resets.extend(reset);
                    p = *body;
                }
                Some(Node::Memo { body, .. }) => p = *body,
                Some(Node::Quant {
                    kind: Quant::Choose,
                    binds,
                    body,
                }) if self.debugger.is_none() => {
                    for slot in resets {
                        self.set_slot(slot, Handle::EMPTY);
                    }
                    return self
                        .choose(code, binds, *body, Some(field))
                        .map(Some)
                        .map_err(Error::of_part);
                }
                _ => return Ok(None),
            }
        }
    }

    /// Refuses `view` when it has no value in the state being keyed or in one
    /// that `symmetry` makes of it. The key comes from one state of the class,
    /// and which one is a matter of order. An error of the `VIEW` ends the
    /// search, so it may not depend on that. No model of the random grids
    /// needed this: `VIEW` is tested before the search and its `CHOOSE` while
    /// it runs. It guards what those two may miss.
    ///
    /// # Errors
    /// The refusal, a stop of the run, or a value that cannot be permuted.
    pub fn settle_view(
        &mut self,
        code: &Code,
        view: &Check,
        symmetry: &Symmetry,
    ) -> Result<(), Error> {
        let Some(conjunct) = view.conjuncts.first() else {
            return Ok(());
        };
        if !self.tests_permuted() || always_has_value(code, conjunct.p) {
            return Ok(());
        }
        let decided = self.decided();
        let reading = crate::eq3::reading_mark();
        let state = self.s1.clone();
        let mut row = state.clone();
        for index in 0..=symmetry.len() {
            // The state itself comes first.
            if let Some(map) = index.checked_sub(1) {
                symmetry.permuted_row(&mut self.heap, map, &state, &mut row)?;
            }
            std::mem::swap(&mut self.s0, &mut row);
            let old = self.enter(view.frame);
            let value = self.eval_norm(code, conjunct.p);
            self.leave(old);
            std::mem::swap(&mut self.s0, &mut row);
            match value {
                Ok(_) => {}
                Err(e) if ends_anyway(&e) => return Err(e),
                Err(_) => {
                    return Err(self.permuted_order("a VIEW that fails in some permuted state"));
                }
            }
        }
        self.undo(&decided, reading)?;
        Ok(())
    }

    /// Refuses a library call that reads the order or the names of permuted
    /// values in `args`. In an element that is only tried, also one with an
    /// effect that [`Self::undo`] does not take back, such as a random draw or a
    /// register write. The binder lets no reduction pass a model with one.
    pub(crate) fn permuted_call(&self, op: StdOp, args: &[Handle]) -> Result<(), Error> {
        let kept = !matches!(op, StdOp::TlcPrint | StdOp::TlcPrintT | StdOp::TlcTLCGet);
        if self.tries.is_some() && op.impure() && kept {
            return Err(self.permuted_order(&op.qualified_name()));
        }
        if !self.tests_permuted() || op.renaming() != Renaming::UnlessMoved {
            return Ok(());
        }
        let depends = if op == StdOp::SequencesExtFoldSeq {
            // It folds a sequence in its own order, and another function in
            // the order of its domain.
            args.iter().any(|&a| {
                self.heap.kind(a) == Some(Kind::Fcn)
                    && self
                        .heap
                        .view(a)
                        .keys()
                        .iter()
                        .any(|&k| self.holds_permuted(k))
            })
        } else {
            args.iter().any(|&a| self.holds_permuted(a))
        };
        if depends {
            return Err(self.permuted_order(&op.qualified_name()));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::expect_used, reason = "small explicit machine controls")]

    use std::sync::Arc;

    use super::*;
    use crate::memo::Memo;
    use crate::{Opts, Store};

    #[test]
    fn a_tried_element_has_no_effect_that_stays() {
        let store = Arc::new(Store::default());
        store.note_prints();
        let mut m = Machine::new(store, 1, Opts::default(), Memo::default());
        m.output_limits = Some((10, 100));
        m.frame = vec![Handle::EMPTY];
        m.print("before".into()).expect("a line");
        let used = m.output_used;
        let mut decided = m.decided();
        // Lines, their count and a value computed on the way are taken back.
        let tried = m.attempt(&mut decided, |m| {
            m.print("tried".into())?;
            m.frame[0] = Handle::TRUE;
            m.transient_slots.push(0);
            Ok(())
        });
        assert!(tried.is_ok());
        assert_eq!(m.printed, ["before"]);
        assert_eq!((m.output_used, m.output_failure), (used, None));
        assert_eq!(m.frame, [Handle::EMPTY]);
        assert_eq!(m.thunk_mark(), 0);
        // A warning drops the reduction.
        let tried = m.attempt(&mut decided, |m| {
            m.warnings.push((0, 0));
            Ok(())
        });
        assert!(tried.expect_err("a warning").message().contains("warns"));
        assert_eq!(m.warnings, []);
        // A draw or a register write does so before it takes place.
        let one = Handle::int(1).expect("a number");
        let set = m.heap.set_sorted(&[one]);
        for (op, args) in [
            (StdOp::TlcRandomElement, vec![set]),
            (StdOp::RandomizationRandomSubset, vec![one, set]),
            (StdOp::TlcTLCSet, vec![one, one]),
        ] {
            let tried = m.attempt(&mut decided, |m| crate::stdlib::call(m, op, &args));
            let error = tried.expect_err("an effect");
            assert!(error.message().contains(PERMUTED_ORDER), "{error:?}");
            assert!(error.message().contains(op.name()), "{error:?}");
        }
        assert_eq!(m.draws, 0);
        assert!(m.heap.store().order_of_permuted_used());
    }
}
