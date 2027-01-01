//! Search over a layout inferred from `Init`, for a model whose configured
//! invariants give no usable finite layout.
//!
//! The layout is the one `symbolic-path` infers
//! ([`InferredPathDialect`]). Each trial binds the relation over its layout
//! and searches it. An assignment that leaves the layout is recorded on its
//! exact source guard, so the search refuses only when an admitted reachable
//! state takes one; the next trial then binds over the layout grown by the
//! recorded alternatives. A search that ends without that refusal is exact.
//! The packed strategy runs the same loop ([`over_packed_layouts`]).

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use crate::bdd::{Bdd, Manager};
use crate::bind::SEARCH_BIT_LIMIT;
use crate::error::{Error, LayoutExit, require};
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::model::{Bound, Cx, Path, paired};
use crate::ordered::OrderedMap;
use crate::packed::lower::{CHECKED_BIT_LIMIT, STATE_BIT_LIMIT};
use crate::path::{self, InferredPathDialect, Refused, Trial};
use crate::property::infer;
use crate::pyrepr::Key;
use crate::report::Row;
use crate::symmetry::permuted::Renamings;
use crate::temporal;
use crate::witness::Trace;

/// Values outside one trial's layout, by the guard of the assignment that
/// takes them: under each guard, the states where the assigned value is that
/// one. Several fields can leave on the same guard.
#[derive(Debug, Default)]
pub(crate) struct Growth {
    by_guard: OrderedMap<Bdd, OrderedMap<(String, Key), Vec<Bdd>>>,
}

impl Growth {
    /// An encoded state only matters if it occurs in a reached layer.
    /// Keep the terms separate, without building their union or testing
    /// each one against the Cartesian product of all the fields. A large
    /// guard is not joined with the values either ([`paired`]).
    pub(crate) fn record(
        &mut self,
        cx: &mut Cx<'_>,
        path: &Path,
        outside: &OrderedMap<Key, Bdd>,
        guard: &Bdd,
    ) -> Result<(), Error> {
        if outside.is_empty() {
            return Ok(());
        }
        let Some(Key::Model(name)) = path.first() else {
            return Err(Error::Bug("a layout path without its variable".to_owned()));
        };
        let any = cx.manager.any(outside.values())?;
        cx.model.record_outside(cx.manager, guard, &any)?;
        for (key, predicate) in outside.iter() {
            let Some((guard, predicate)) = paired(cx.manager, guard, predicate)? else {
                continue;
            };
            let key = (name.clone(), infer::escape_key(cx, path, key));
            let taken = self
                .by_guard
                .get_or_insert_with(guard, OrderedMap::new)
                .get_or_insert_with(key, Vec::new);
            if !taken.contains(&predicate) {
                taken.push(predicate);
            }
        }
        Ok(())
    }

    /// Collect every escaped value at the first layer needing a wider
    /// layout, including those of steps whose destination is excluded.
    pub(crate) fn at(&self, manager: &mut Manager, layer: &Bdd) -> Result<infer::Escapes, Error> {
        let mut alternatives: OrderedMap<String, OrderedMap<Key, ()>> = OrderedMap::new();
        for (guard, values) in self.by_guard.iter() {
            let hit = manager.and(layer, guard)?;
            if manager.is_false(&hit) {
                continue;
            }
            for ((name, key), taken) in values.iter() {
                let known = alternatives.get(name);
                if known.is_some_and(|keys| keys.contains_key(key)) {
                    continue;
                }
                for predicate in taken {
                    let emitted = manager.and(&hit, predicate)?;
                    if !manager.is_false(&emitted) {
                        alternatives
                            .get_or_insert_with(name.clone(), OrderedMap::new)
                            .insert(key.clone(), ());
                        break;
                    }
                }
            }
        }
        Ok(alternatives
            .iter()
            .map(|(name, keys)| (name.clone(), keys.keys().cloned().collect()))
            .collect())
    }
}

/// The most layouts one check searches. Every trial adds an alternative to
/// some field, so a counter needs one trial per value.
pub const TRIALS: usize = infer::FIELD_LIMIT;

/// Why no inferred layout answered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unanswered {
    /// The refusal of the bind, of the attempt or of the layout's growth, or
    /// a stop.
    pub error: Error,
    /// Where the source raises a refusal, when an expression did.
    pub location: Option<String>,
}

impl Unanswered {
    /// The refusal of a check whose configured layout failed with `declared`
    /// and whose inferred layout failed with this. When no invariant declares
    /// a layout, the inference is what the user has to know about. Otherwise
    /// the declared layout's refusal comes first and this one after it: a
    /// repaired declaration helps only when the rest of the model can be
    /// represented. The same reason is given once. A false assumption and an
    /// operator that failed in a reached state do not depend on the layout
    /// and stand alone.
    ///
    /// ```
    /// use dive_symbolic::{Error, Unanswered};
    ///
    /// let inferred = Unanswered {
    ///     error: Error::refusal("operator arity"),
    ///     location: Some("line 3, col 9 to line 3, col 12 of module M".to_owned()),
    /// };
    /// assert_eq!(
    ///     inferred.after(Error::NoLayout("no layout".to_owned())).to_string(),
    ///     "operator arity at line 3, col 9 to line 3, col 12 of module M \
    ///      (no configured invariant declares a finite layout, so one was inferred from Init)"
    /// );
    /// assert_eq!(
    ///     inferred.after(Error::refusal("duplicate type declaration y")).to_string(),
    ///     "duplicate type declaration y (the layout inferred from Init was refused too: \
    ///      operator arity at line 3, col 9 to line 3, col 12 of module M)"
    /// );
    /// let same = Error::refusal("operator arity");
    /// assert_eq!(inferred.after(same.clone()), same);
    /// ```
    #[must_use]
    pub fn after(&self, declared: Error) -> Error {
        if matches!(
            declared,
            Error::FalseAssumption { .. } | Error::ReachedPartial { .. }
        ) || !matches!(declared, Error::NoLayout(_))
            && declared.to_string() == self.error.to_string()
        {
            return declared;
        }
        let at = self
            .location
            .as_ref()
            .map_or_else(String::new, |location| format!(" at {location}"));
        Error::refusal(if matches!(declared, Error::NoLayout(_)) {
            format!(
                "{}{at} (no configured invariant declares a finite layout, so one was inferred from Init)",
                self.error
            )
        } else {
            format!(
                "{declared} (the layout inferred from Init was refused too: {}{at})",
                self.error
            )
        })
    }
}

/// Searches `input` over an inferred layout.
///
/// # Errors
///
/// A refusal of the bind, of the search or of the layout's growth, or a
/// stop.
pub fn search(
    input: &SymbolicInput,
    image_threads: usize,
    limits: &Limits,
) -> Result<(Row, Option<(Trace, bool)>), Unanswered> {
    located(input, (SEARCH_BIT_LIMIT, false), limits, true, |cx| {
        cx.image_threads = image_threads;
        let (mut row, trace) = temporal::search(cx, &input.temporal)?;
        let found = temporal::finish(cx, &input.temporal, &mut row, trace)?;
        Ok((row, found))
    })
}

/// Runs `attempt` on the relation of `input` bound over an inferred layout,
/// again over a grown layout each time it returns
/// [`Error::LeavesLayout`].
///
/// `attempt` must return that error whenever a state it expands takes an
/// assignment outside the layout: any other result is taken as exact.
///
/// ```no_run
/// # fn run(input: &dive_symbolic::SymbolicInput) -> Result<(), dive_symbolic::Error> {
/// let limits = dive_symbolic::Limits::default();
/// let width = dive_symbolic::over_layouts(input, &limits, |cx| Ok(cx.model.width))?;
/// # let _ = width;
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// A refusal of the bind, of `attempt` or of the layout's growth, or a
/// stop. Under `SYMMETRY` every layout is closed under the group, and the
/// refusals of [`permuted::bind`](crate::symmetry::permuted::bind)'s proof apply.
pub fn over_layouts<T>(
    input: &SymbolicInput,
    limits: &Limits,
    attempt: impl FnMut(&mut Cx<'_>) -> Result<T, Error>,
) -> Result<T, Error> {
    located(input, (SEARCH_BIT_LIMIT, false), limits, false, attempt)
        .map_err(|unanswered| unanswered.error)
}

/// [`over_layouts`] for a packed program. A layout of more than
/// [`STATE_BIT_LIMIT`] bits is refused as soon as it is sized, before the
/// model's actions and properties are bound over it. A refusal comes with its
/// place in the source.
///
/// ```no_run
/// # fn run(input: &dive_symbolic::SymbolicInput) -> Result<(), dive_symbolic::Error> {
/// use dive_symbolic::packed::checked::CheckedProgram;
///
/// let limits = dive_symbolic::Limits::default();
/// let program = dive_symbolic::over_packed_layouts(input, &limits, CheckedProgram::lower)
///     .map_err(|unanswered| unanswered.error)?;
/// # let _ = program;
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// As [`over_layouts`].
pub fn over_packed_layouts<T>(
    input: &SymbolicInput,
    limits: &Limits,
    attempt: impl FnMut(&mut Cx<'_>) -> Result<T, Error>,
) -> Result<T, Unanswered> {
    located(input, (STATE_BIT_LIMIT, true), limits, false, attempt)
}

/// `layout` is the most state bits, and whether a large invariant may be bound
/// as its conjuncts ([`Plan::conjuncts`](crate::allocate::Plan::conjuncts)).
fn located<T>(
    input: &SymbolicInput,
    layout: (u32, bool),
    limits: &Limits,
    reached_only: bool,
    attempt: impl FnMut(&mut Cx<'_>) -> Result<T, Error>,
) -> Result<T, Unanswered> {
    let refused = Rc::default();
    trials(input, layout, limits, reached_only, &refused, attempt).map_err(|error| {
        let location = refused
            .borrow()
            .as_ref()
            .and_then(|refused: &Refused| refused.location(&input.ir, &error));
        Unanswered { error, location }
    })
}

/// [`over_packed_layouts`], growing the layout only by the values that the
/// states of the layer that left it need. Other values count toward the
/// width of every later layout, so this layout can fit where that one does
/// not. It takes more trials.
///
/// `attempt` must search with
/// [`CheckedProgram::search_growing`](crate::packed::checked::CheckedProgram::search_growing),
/// which records those values; an exit without any is refused.
///
/// ```no_run
/// # fn run(input: &dive_symbolic::SymbolicInput) -> Result<(), dive_symbolic::Error> {
/// use dive_symbolic::packed::checked::CheckedProgram;
///
/// let limits = dive_symbolic::Limits::default();
/// let (outcome, _) = dive_symbolic::over_reached_packed_layouts(input, &limits, |cx| {
///     CheckedProgram::lower(cx)?.search_growing(cx, 1, 100_000)
/// })
/// .map_err(|unanswered| unanswered.error)?;
/// # let _ = outcome;
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// As [`over_packed_layouts`].
pub fn over_reached_packed_layouts<T>(
    input: &SymbolicInput,
    limits: &Limits,
    attempt: impl FnMut(&mut Cx<'_>) -> Result<T, Error>,
) -> Result<T, Unanswered> {
    // A failed attempt with other layouts does not count.
    limits.discard_bounds();
    limits.reset_large_values();
    located(input, (CHECKED_BIT_LIMIT, true), limits, true, attempt)
}

fn trials<T>(
    input: &SymbolicInput,
    (state_bits, conjuncts): (u32, bool),
    limits: &Limits,
    reached_only: bool,
    refused: &Rc<RefCell<Option<Refused>>>,
    mut attempt: impl FnMut(&mut Cx<'_>) -> Result<T, Error>,
) -> Result<T, Error> {
    let renamings = match &input.symmetry {
        None => None,
        Some(declaration) => {
            input.require_unconstrained_actions()?;
            require(
                input.temporal.is_empty(),
                "temporal properties with symmetry over an inferred layout",
            )?;
            Some(Renamings::new(declaration)?)
        }
    };
    let mut layout = None;
    let mut escaped = infer::Escapes::new();
    for _ in 0..TRIALS {
        limits.check()?;
        let mut manager = Manager::new(limits)?;
        let mut bound = path::bind_inferred(
            &mut manager,
            input,
            Trial {
                renamings: renamings.as_ref(),
                layout: layout.take(),
                reached_only,
                state_bits,
                conjuncts,
            },
            refused,
            limits,
        )?;
        let outcome = {
            let ir = Arc::clone(&bound.model.doc.ir);
            let mut cx = Cx::new(&ir, &mut manager, &mut bound.model, &*bound.dialect, limits);
            attempt(&mut cx)
        };
        match outcome {
            Err(Error::LeavesLayout(_)) => {}
            done => return done,
        }
        escaped = bound
            .dialect
            .as_any()
            .downcast_ref::<InferredPathDialect>()
            .ok_or_else(|| Error::Bug("an inferred bind without its dialect".to_owned()))?
            .escapes();
        if escaped.is_empty() {
            return Err(Error::LeavesLayout(LayoutExit::Reached));
        }
        let Bound { model, dialect } = &mut bound;
        let ir = Arc::clone(&model.doc.ir);
        let mut cx = Cx::new(&ir, &mut manager, model, &**dialect, limits);
        if let Some(renamings) = &renamings {
            escaped = renamings.close(&escaped)?;
        }
        layout = Some(infer::grow_layout(&mut cx, &escaped)?);
    }
    Err(infer::gave_up(&escaped))
}
