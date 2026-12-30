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

impl Machine {
    /// Whether this machine tests its choices against a reduction.
    pub(crate) fn tests_permuted(&self) -> bool {
        self.test_permuted && self.heap.store().permuted().is_some()
    }

    /// Whether `h` may hold a model value that the reduction permutes.
    fn holds_permuted(&self, h: Handle) -> bool {
        self.heap
            .store()
            .permuted()
            .is_some_and(|ids| holds(&self.heap, ids, h, 0))
    }

    /// The refusal for `what`. The compiler's bounded folding only leaves
    /// the expression for the search to evaluate, so it records nothing.
    fn permuted_order(&self, what: &str) -> Error {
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
        let output = (self.printed.len(), self.warnings.len());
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
        self.printed.truncate(output.0);
        self.warnings.truncate(output.1);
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
                    return self.choose(code, binds, *body, Some(field)).map(Some);
                }
                _ => return Ok(None),
            }
        }
    }

    /// Refuses `view` when it has no value in the state being keyed or in one
    /// that `symmetry` makes of it. The key comes from one state of the class,
    /// and which one is a matter of order. An error of the `VIEW` ends the
    /// search, so it may not depend on that.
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
        let output = (self.printed.len(), self.warnings.len());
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
                Err(e)
                    if matches!(e.kind(), ErrorKind::Stop | ErrorKind::Internal)
                        || e.message().contains(PERMUTED_ORDER) =>
                {
                    return Err(e);
                }
                Err(_) => {
                    return Err(self.permuted_order("a VIEW that fails in some permuted state"));
                }
            }
        }
        self.printed.truncate(output.0);
        self.warnings.truncate(output.1);
        Ok(())
    }

    /// Refuses a library call that reads the order or the names of permuted
    /// values in `args`.
    pub(crate) fn permuted_call(&self, op: StdOp, args: &[Handle]) -> Result<(), Error> {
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
