//! One check of one or more revisions.
//!
//! A [`Session`] is the Python engine's `check_revisions` loop as a pure
//! driver: the caller exports each revision and hands the bound document to
//! [`Session::step`]; the session keeps what the next revision may reuse (the
//! manager, the previous model and its layers) and returns one [`Step`] per
//! revision. The caller validates a [`Finding`], publishes files and prints
//! the row.
//!
//! This file is complete. The loop body ([`Session::attempt`]) is
//! `engine.py`'s `check_revisions` branch for branch, and every branch calls
//! a function in the file of the slice that ports it:
//!
//! | Branch | Function | Slice |
//! |---|---|---|
//! | bind, with the value-permutation retry | [`bind::step`] | K5, E4 |
//! | whole-values fallback | [`whole::whole_record_layout`], [`whole::bind`], [`whole::recheck`], [`whole::step`] | W1, W2 |
//! | `--verify-predicate`, `--prove-inductive` | [`predicate::step`], [`whole::verify`] | E5, W2 |
//! | fresh search | [`step`](crate::search::step) | K6 |
//! | search after a previous revision | [`recheck::step`] | E6 |
//! | `--refine-domains` | [`refine::step`], [`refine::recheck`], [`refine::domain_members`] | E7 |
//! | `--write-predicate` | [`predicate::store`], [`whole::save`] | E5, W2 |
//! | `--property-proof` | [`property::session::step`] | R2 |

use dive_ir::ExprId;

use crate::bdd::Manager;
use crate::bind;
use crate::error::{Coord, Error, require};
use crate::formats;
use crate::induction;
use crate::inferred::{self, Ahead, Unanswered};
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::model::{Bound, Cx};
use crate::path;
use crate::predicate;
use crate::property;
use crate::recheck;
use crate::refine;
use crate::report::{Row, Status};
use crate::temporal;
use crate::whole;
use crate::witness::Trace;

/// The layout invariant a check uses when the caller names none.
pub const DEFAULT_TYPE_INVARIANT: &str = "TypeInvariant";

/// What a session is asked to establish for each revision.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum Mode {
    /// Exhaustive reachability: counts, or a counterexample.
    #[default]
    Search,
    /// Try the conjunction of the configured invariants as an induction
    /// hypothesis (`--prove-inductive`).
    ProveInductive,
    /// Prove one configured invariant by finite closure
    /// (`--property-proof NAME`).
    PropertyProof {
        /// The invariant's configured name.
        property: String,
    },
}

/// The options of a session. They hold for every revision.
///
/// ```
/// use dive_symbolic::{Mode, Options};
///
/// let mut options = Options::default();
/// options.mode = Mode::ProveInductive;
/// assert!(options.type_invariant.is_none() && !options.refine_domains);
/// // `Debug` says whether there is a proof key and never prints it.
/// options.proof_key = Some(vec![7; 32]);
/// assert!(format!("{options:?}").contains("proof_key: Some(..)"));
/// ```
#[derive(Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each flag is one independent command-line switch"
)]
pub struct Options {
    /// What to establish.
    pub mode: Mode,
    /// The configured invariant that declares the finite layout. Outside a
    /// property proof the default is [`DEFAULT_TYPE_INVARIANT`].
    pub type_invariant: Option<String>,
    /// Learn the members of wide set fields during reachability
    /// (`--refine-domains`).
    pub refine_domains: bool,
    /// Ablation: allocate each variable whole, in declaration order.
    pub order_by_path: bool,
    /// Ablation: compute each action image in one operation.
    pub single_partition: bool,
    /// Ablation: start every set-domain refinement pass from `Init` instead
    /// of from the layers the previous pass had closed.
    pub restart_refinement: bool,
    /// The bytes of the predicate file to check for induction
    /// (`--verify-predicate`). The caller reads at most one byte more than
    /// the file limit, so an oversized file is refused by name.
    pub verify_predicate: Option<Vec<u8>>,
    /// Whether the closed set of a successful search is wanted as a
    /// predicate file (`--write-predicate`).
    pub write_predicate: bool,
    /// Whether the caller publishes a counterexample to a file (`--trace`)
    /// and so reports `trace_file` where it would report `trace`. A
    /// strategy that reserves the position of either key needs to know
    /// which.
    pub trace_file: bool,
    /// Whether a later revision or a predicate output may reuse this
    /// revision's whole-values closure.
    pub retain: bool,
    /// Whether refined searches keep their layers for later revisions.
    pub keep_refined_layers: bool,
    /// The local proof key, when the caller has a qualifying one. Seals and
    /// receipts are made and trusted only with it.
    pub proof_key: Option<Vec<u8>>,
    /// Threads an image may use. Zero uses the one-thread default.
    pub image_threads: usize,
    /// Let a one-shot search drop its history under node pressure.
    /// Leave off when later revisions may reuse its layers.
    pub adaptive_layers: bool,
}

impl std::fmt::Debug for Options {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Every field is named, so a new one cannot be left out.
        let Self {
            mode,
            type_invariant,
            refine_domains,
            order_by_path,
            single_partition,
            restart_refinement,
            verify_predicate,
            write_predicate,
            trace_file,
            retain,
            keep_refined_layers,
            proof_key,
            image_threads,
            adaptive_layers,
        } = self;
        let key = if proof_key.is_some() {
            "Some(..)"
        } else {
            "None"
        };
        f.debug_struct("Options")
            .field("mode", mode)
            .field("type_invariant", type_invariant)
            .field("refine_domains", refine_domains)
            .field("order_by_path", order_by_path)
            .field("single_partition", single_partition)
            .field("restart_refinement", restart_refinement)
            .field("verify_predicate", verify_predicate)
            .field("write_predicate", write_predicate)
            .field("trace_file", trace_file)
            .field("retain", retain)
            .field("keep_refined_layers", keep_refined_layers)
            .field("proof_key", &format_args!("{key}"))
            .field("image_threads", image_threads)
            .field("adaptive_layers", adaptive_layers)
            .finish()
    }
}

/// A counterexample candidate of one revision.
#[derive(Clone, Debug, PartialEq)]
pub struct Finding {
    /// The unvalidated trace.
    pub trace: Trace,
    /// Whether this is the session's first finding. Only the first one is
    /// published to the caller's trace file; later ones stay in their rows.
    pub first: bool,
    /// Whether the temporal properties are known to have a value on every
    /// initial state where TLC evaluates them before it reports this finding.
    /// When not, an evaluation error of one may come first, and the caller
    /// must look for it before it reports the finding. `false` is always
    /// safe, and is right for an engine that does not evaluate the properties
    /// on all initial states; `true` is right without temporal properties.
    pub initial_temporal: bool,
}

/// Whether the session takes another revision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// The next revision may follow.
    Continue,
    /// The session is over with this status once the row is delivered. The
    /// row may be one without a result, a refusal or a stop that carries
    /// the strategy's own fields ([`Row::without_format`]).
    Stop(Status),
}

/// The result of one revision.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct Step {
    /// The revision's row, without the tail: the caller validates the
    /// finding, then adds `format`, `module`, `config` and `seconds`
    /// ([`Row::validated`], [`Row::envelope`], [`Row::seconds`]), for every
    /// step alike. The row decides where those keys go and whether it has a
    /// `format`.
    pub row: Row,
    /// A counterexample candidate. The row reports a violation only after
    /// the caller has replayed it.
    pub finding: Option<Finding>,
    /// Why direct induction (`--prove-inductive`) failed. Its states are a
    /// candidate that the caller replays, and they need not be reachable.
    pub induction: Option<induction::Failure>,
    /// The bytes of the predicate file to publish.
    pub predicate: Option<Vec<u8>>,
    /// Whether the session takes another revision.
    pub flow: Flow,
}

/// The model a revision was bound to.
enum Current {
    /// The bit-level source model.
    Bits(Box<Bound>),
    /// The whole-values model.
    Whole(whole::Model),
}

/// Whether the search reached a state whose action leaves the layout.
fn escaped(error: &Error) -> bool {
    matches!(error, Error::LeavesLayout(_))
}

/// One check of one or more revisions.
///
/// ```
/// use dive_symbolic::{Limits, Session, Status};
///
/// let session = Session::new(Limits::default());
/// assert_eq!(session.finish(), Status::Success);
/// ```
pub struct Session {
    pub(crate) limits: Limits,
    pub(crate) manager: Option<Manager>,
    pub(crate) previous: Option<Bound>,
    pub(crate) previous_whole: Option<whole::Model>,
    pub(crate) violated: bool,
    /// The invariant the last revision chose as its layout, when none was
    /// named and no `TypeInvariant` is configured.
    pub(crate) layout_name: Option<String>,
    /// Whether the last revision was refused while binding its layout.
    unbound: bool,
    pub(crate) property: property::session::State,
    pub(crate) refine: refine::State,
}

impl Session {
    /// A session under `limits`. The manager is created when the first
    /// revision is bound.
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            manager: None,
            previous: None,
            previous_whole: None,
            violated: false,
            layout_name: None,
            unbound: false,
            property: property::session::State::default(),
            refine: refine::State::default(),
        }
    }

    /// The session's limits.
    #[must_use]
    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    /// What a property proof carries between revisions.
    pub fn property_state(&mut self) -> &mut property::session::State {
        &mut self.property
    }

    /// What refinement carries between revisions.
    pub fn refine_state(&mut self) -> &mut refine::State {
        &mut self.refine
    }

    /// Whether a revision so far produced a counterexample candidate.
    #[must_use]
    pub fn violated(&self) -> bool {
        self.violated
    }

    /// The status of a session whose revisions all returned
    /// [`Flow::Continue`].
    #[must_use]
    pub fn finish(&self) -> Status {
        if self.violated {
            Status::Violation
        } else {
            Status::Success
        }
    }

    /// Forgets the manager and everything bound in it.
    pub fn reset(&mut self) {
        self.unbind();
        self.refine.resume = None;
        self.manager = None;
    }

    /// Forgets the bound models, keeping the manager that a refinement
    /// pass's closed layers live in.
    pub(crate) fn unbind(&mut self) {
        self.previous = None;
        self.previous_whole = None;
        self.layout_name = None;
    }

    /// Checks the next revision.
    ///
    /// The routes are `engine.py`'s `run`: a property proof has its own
    /// loop; set-domain refinement wraps the loop body in its growth
    /// attempts; a predicate check starts every revision in a fresh manager.
    ///
    /// # Errors
    ///
    /// A refusal, a stop or a bug. The session is over; the caller reports
    /// [`Row::terminal`] as it is, with no tail.
    pub fn step(&mut self, input: &SymbolicInput, options: &Options) -> Result<Step, Error> {
        if let Some(progress) = &self.limits.search_progress {
            progress.clear();
        }
        self.limits.check()?;
        self.limits.reset_large_values();
        if let Mode::PropertyProof { property } = &options.mode {
            let mut step = property::session::step(self, input, options, property)?;
            step.row.serial_workers(options.image_threads);
            return Ok(step);
        }
        if options.refine_domains {
            return match refine::step(self, input, options) {
                Err(error) if escaped(&error) => self.inferred(input, options, error),
                done => done,
            };
        }
        if options.verify_predicate.is_some() || options.mode == Mode::ProveInductive {
            self.reset();
        }
        // The states a wide layout is reached in may fit in a far smaller one.
        let ahead = Ahead::new(&self.limits);
        let answered =
            || ahead.answers(|limits| inferred::search(input, options.image_threads, limits));
        let first = self.previous.is_none() && self.previous_whole.is_none();
        let attempted = if first && options.adaptive_layers && infers(input, options) {
            self.attempt(input, options, None, Some(&answered))
        } else {
            self.attempt(input, options, None, None)
        };
        if let Some(answer) = ahead.answer() {
            return answer.map(|found| self.found(found));
        }
        match attempted {
            // A reached step that leaves the declared layout may be the
            // violation of the invariant that declares it (#2024).
            Err(error) if self.unbound && error.is_unsupported() || escaped(&error) => {
                match ahead.refusal() {
                    Some(refused) => Err(refused.after(error)),
                    None => self.inferred(input, options, error),
                }
            }
            done => done,
        }
    }

    /// A search over a layout inferred from `Init`, for a plain search whose
    /// configured layout `refusal` says is unusable. When the inferred layout
    /// does not answer either, [`Unanswered::after`] gives both reasons. The
    /// refusal stands when the options need the declared layout or name no
    /// configured invariant.
    pub(crate) fn inferred(
        &mut self,
        input: &SymbolicInput,
        options: &Options,
        refusal: Error,
    ) -> Result<Step, Error> {
        if !infers(input, options) {
            return Err(refusal);
        }
        self.previous = None;
        self.previous_whole = None;
        self.layout_name = None;
        let found = match inferred::search(input, options.image_threads, &self.limits) {
            // The layout bound successfully. Keep the reached layer for
            // independent confirmation of this failure in the source model.
            Err(Unanswered {
                error: error @ Error::ReachedPartial { .. },
                ..
            }) => return Err(error),
            Err(unanswered) if unanswered.error.is_unsupported() => {
                return Err(unanswered.after(refusal));
            }
            done => done.map_err(|unanswered| unanswered.error)?,
        };
        Ok(self.found(found))
    }

    /// The step of a search over an inferred layout.
    fn found(&mut self, (mut row, trace): (Row, Option<(Trace, bool)>)) -> Step {
        row.insert("layout", path::INFERRED_LAYOUT);
        let finding = trace.map(|(trace, initial_temporal)| Finding {
            trace,
            first: !std::mem::replace(&mut self.violated, true),
            initial_temporal,
        });
        Step {
            row,
            finding,
            induction: None,
            predicate: None,
            flow: Flow::Continue,
        }
    }

    /// The loop body: binds `input` and checks it once. `learned` narrows
    /// wide set fields to these members; only [`refine::step`] passes it.
    /// The bind asks `answered` ([`bind::Answered`]).
    ///
    /// # Errors
    ///
    /// A refusal, a stop or a bug; during refinement also
    /// [`Error::Grow`] and [`Error::ChangedRelation`].
    #[allow(
        clippy::too_many_lines,
        reason = "one loop body, branch for branch with engine.py's check_revisions"
    )]
    pub fn attempt(
        &mut self,
        input: &SymbolicInput,
        options: &Options,
        learned: Option<&[Coord]>,
        answered: Option<bind::Answered<'_>>,
    ) -> Result<Step, Error> {
        self.unbound = false;
        if options.mode != Mode::Search
            || options.refine_domains
            || options.write_predicate
            || options.verify_predicate.is_some()
            || learned.is_some()
        {
            input.require_unconstrained_actions()?;
        }
        // Without a named layout, the bind reads it from TypeInvariant or
        // from the first configured invariant that declares one
        // (`layout::layout_types`).
        let type_invariant = options.type_invariant.as_deref().or_else(|| {
            input
                .invariants
                .iter()
                .any(|invariant| invariant.name == DEFAULT_TYPE_INVARIANT)
                .then_some(DEFAULT_TYPE_INVARIANT)
        });
        let inductive = options.mode == Mode::ProveInductive;
        let proof_key = options.proof_key.as_deref();
        // Only a search of one revision reads the steps.
        require(
            (input.step_properties.as_ref().is_none_or(Vec::is_empty)
                && input.init_properties.is_empty()
                && input.temporal.is_empty())
                || !(inductive
                    || options.refine_domains
                    || options.write_predicate
                    || options.verify_predicate.is_some()
                    || self.previous.is_some()
                    || self.previous_whole.is_some()),
            "action properties outside a search of one revision",
        )?;
        if self.manager.is_none() {
            self.manager = Some(Manager::new(&self.limits)?);
        }
        let Some(manager) = self.manager.as_mut() else {
            return Err(Error::Bug("the session has no manager".to_owned()));
        };

        // The representation that did the previous successful check owns its
        // nodes. Whole-value search is a separate representation for an
        // exhaustive closure the bit-level layout refuses.
        let request = bind::Request {
            input,
            type_invariant,
            order_by_path: options.order_by_path,
            single_partition: options.single_partition,
            learned,
            direct_induction: inductive && options.verify_predicate.is_none(),
            // Every check below reads the invalid sources: the search
            // and induction through `search::first_violation`.
            defer_escapes: true,
        };
        let mut cached = None;
        let eligible = !(options.refine_domains
            || options.order_by_path
            || options.single_partition
            || inductive
            || !input.action_constraints.is_empty()
            || !input.init_properties.is_empty()
            || input
                .step_properties
                .as_ref()
                .is_some_and(|p| !p.is_empty())
            || !input.temporal.is_empty());
        let (bits, layout) = match bind::step_unless(manager, &request, &self.limits, answered) {
            Ok(bound) => {
                // Preserve the whole-values encoding for record models that
                // filter a layout in Init, and for deferred escapes. Neither
                // needs a bit-level refusal to select that representation.
                let invalid = bound.model.has_invalid(manager);
                let repeated = bound.model.record_layout && bound.model.repeated_init;
                let prefer_whole = !bound.model.refining && (invalid || repeated);
                let layout = whole_layout(input, type_invariant, eligible && prefer_whole)?;
                let keep_bits = layout.is_none() || !invalid;
                (keep_bits.then_some(bound), layout)
            }
            Err(error) if error.is_unsupported() => {
                let Some(layout) = whole_layout(input, type_invariant, eligible)? else {
                    self.unbound = true;
                    return Err(error);
                };
                (None, Some(layout))
            }
            Err(error) => return Err(error),
        };
        let mut whole = None;
        if let Some((layout, chosen)) = layout {
            if chosen != self.layout_name {
                self.previous_whole = None;
            }
            if let Some(previous) = self.previous_whole.as_mut() {
                cached = whole::recheck(previous, input, layout)?.map(|row| (row, None));
            }
            let result = match self.previous_whole.take() {
                Some(previous) if cached.is_some() => Ok(previous),
                _ => whole::bind(input, layout, &self.limits),
            };
            match result {
                Ok(mut model) => {
                    // A filtered record layout may bind in both representations
                    // but need the bit evaluator for an invariant or action.
                    // Keep that complete, escape-free binding until the fresh
                    // whole-values search answers. Proofs keep their encoding.
                    let try_both = bits.is_some()
                        && cached.is_none()
                        && !options.write_predicate
                        && options.verify_predicate.is_none();
                    if try_both {
                        match whole::step(&mut model, options.retain) {
                            Ok(answer) => cached = Some(answer),
                            Err(Error::Refusal(_)) => {}
                            Err(error) => return Err(error),
                        }
                    }
                    if !try_both || cached.is_some() {
                        whole = Some((model, chosen));
                    }
                }
                // A repeated equality need not reference the named layout
                // in Init, or its domain can require the bit evaluator.
                Err(error) if error.is_unsupported() && bits.is_some() => {}
                Err(error) => {
                    self.unbound = true;
                    return Err(error);
                }
            }
        }
        let mut current = if let Some((model, chosen)) = whole {
            self.layout_name = chosen;
            self.previous = None;
            Current::Whole(model)
        } else if let Some(bound) = bits {
            // A revision laid out by another invariant starts afresh.
            if bound.model.layout_name != self.layout_name {
                self.previous = None;
            }
            self.layout_name.clone_from(&bound.model.layout_name);
            self.previous_whole = None;
            Current::Bits(Box::new(bound))
        } else {
            return Err(Error::Bug("no representation for the session".to_owned()));
        };

        if options.verify_predicate.is_some() || inductive {
            let mut shown = None;
            let (failed, authorized) = match &mut current {
                Current::Whole(model) => {
                    let predicate = options.verify_predicate.as_deref().ok_or_else(|| {
                        Error::Bug("whole-values induction without a predicate".to_owned())
                    })?;
                    let verified = whole::verify(model, predicate, proof_key)?;
                    (verified.failed, Some(verified.authorized))
                }
                Current::Bits(bound) => {
                    let mut cx = Cx::new(
                        &input.ir,
                        manager,
                        &mut bound.model,
                        &*bound.dialect,
                        &self.limits,
                    );
                    let failed = if options.verify_predicate.is_some() {
                        predicate::step(&mut cx, options.verify_predicate.as_deref())?
                    } else {
                        shown = predicate::inductive(&mut cx)?;
                        shown.as_ref().map(|failure| failure.obligation.clone())
                    };
                    (failed, None)
                }
            };
            let mut row = Row::new();
            row.insert("format", formats::REPORT)
                .reserve("module")
                .reserve("config")
                .insert(
                    "proof",
                    if failed.is_some() {
                        "inconclusive"
                    } else {
                        "inductive-safety"
                    },
                )
                .insert("failed_obligation", failed.clone())
                .reserve("seconds");
            if let Some(authorized) = authorized {
                row.insert("encoding", "whole-values")
                    .insert("authorized_closure", authorized);
            }
            if let Some(name) = &self.layout_name {
                row.insert("layout", format!("invariant:{name}"));
            }
            row.serial_workers(options.image_threads);
            let flow = if failed.is_some() {
                Flow::Stop(Status::Unsupported)
            } else {
                Flow::Continue
            };
            return Ok(Step {
                row,
                finding: None,
                induction: shown,
                predicate: None,
                flow,
            });
        }

        let (mut row, trace, predicate) = match &mut current {
            Current::Whole(model) => {
                let (mut row, trace) = match cached {
                    Some(answer) => answer,
                    None => whole::step(model, options.retain)?,
                };
                row.serial_workers(options.image_threads);
                let predicate = if options.write_predicate {
                    whole::save(model, proof_key)?
                } else {
                    None
                };
                (row, trace.map(|trace| (trace, true)), predicate)
            }
            Current::Bits(bound) => {
                let mut cx = Cx::new(
                    &input.ir,
                    manager,
                    &mut bound.model,
                    &*bound.dialect,
                    &self.limits,
                );
                cx.image_threads = options.image_threads;
                let previous = self.previous.as_ref();
                cx.adaptive_layers = options.adaptive_layers
                    && previous.is_none()
                    && !options.retain
                    && !options.write_predicate
                    && !options.refine_domains;
                let (mut row, trace) = if options.refine_domains {
                    cx.resume = self.refine.resume.take();
                    let checked = refine::recheck(&mut cx, previous, options.keep_refined_layers);
                    self.refine.resume = cx.resume.take().filter(|_| !options.restart_refinement);
                    self.refine.resumed += usize::from(cx.resumed);
                    checked?
                } else if let Some(previous) = previous {
                    recheck::step(&mut cx, previous)?
                } else {
                    temporal::search(&mut cx, &input.temporal)?
                };
                if options.refine_domains {
                    // The members each narrowed field kept: the next
                    // revision's hints. `refine::step` takes it off the row.
                    row.insert("domain_members", refine::domain_members(&mut cx)?);
                }
                let trace = temporal::finish(&mut cx, &input.temporal, &mut row, trace)?;
                let closed = cx
                    .model
                    .complete
                    .as_ref()
                    .map(|complete| complete.reached.clone());
                let predicate = match closed {
                    Some(reached) if options.write_predicate => {
                        Some(predicate::store(&mut cx, &reached)?)
                    }
                    _ => None,
                };
                (row, trace, predicate)
            }
        };

        if let Some(name) = &self.layout_name {
            row.insert("layout", format!("invariant:{name}"));
        }
        let finding = trace.map(|(trace, initial_temporal)| Finding {
            trace,
            first: !std::mem::replace(&mut self.violated, true),
            initial_temporal,
        });
        let flow = if options.refine_domains && finding.is_some() {
            Flow::Stop(Status::Violation)
        } else {
            Flow::Continue
        };
        match current {
            Current::Bits(bound) => {
                self.previous = Some(*bound);
                self.previous_whole = None;
            }
            Current::Whole(model) => {
                self.previous = None;
                self.previous_whole = finding.is_none().then_some(model);
            }
        }
        Ok(Step {
            row,
            finding,
            induction: None,
            predicate,
            flow,
        })
    }
}

/// The layout of the whole-values route when the bit-level bind refuses
/// or prefers whole values: the named layout invariant if it has a record
/// layout, or else the first configured invariant with one, and the chosen
/// name when none was named. `None` when the route does not apply.
///
/// # Errors
///
/// An error while reading a layout.
fn whole_layout(
    input: &SymbolicInput,
    type_invariant: Option<&str>,
    eligible: bool,
) -> Result<Option<(ExprId, Option<String>)>, Error> {
    if !eligible {
        return Ok(None);
    }
    if let Some(name) = type_invariant {
        let layouts: Vec<ExprId> = input
            .invariants
            .iter()
            .filter(|invariant| invariant.name == name)
            .map(|invariant| invariant.expr)
            .collect();
        let &[layout] = layouts.as_slice() else {
            return Ok(None);
        };
        return Ok(whole::whole_record_layout(input, layout)?.then_some((layout, None)));
    }
    // The first configured invariant with a record layout.
    for invariant in &input.invariants {
        if whole::whole_record_layout(input, invariant.expr)? {
            return Ok(Some((invariant.expr, Some(invariant.name.clone()))));
        }
    }
    Ok(None)
}

/// Whether a layout inferred from `Init` may replace the declared one:
/// only for a plain search, and not where the options name no configured
/// invariant.
fn infers(input: &SymbolicInput, options: &Options) -> bool {
    let named = options.type_invariant.as_ref().is_none_or(|name| {
        input
            .invariants
            .iter()
            .any(|invariant| invariant.name == *name)
    });
    named
        && options.mode == Mode::Search
        && options.verify_predicate.is_none()
        && !(options.write_predicate || options.order_by_path || options.single_partition)
}

#[cfg(test)]
mod tests {
    use super::{Flow, Mode, Options, Session};
    use crate::limits::Limits;
    use crate::report::Status;

    #[test]
    fn options_do_not_print_their_key() {
        let mut options = Options::default();
        assert!(format!("{options:?}").contains("proof_key: None"));
        options.proof_key = Some(vec![0xa7; 32]);
        options.image_threads = 3;
        for shown in [format!("{options:?}"), format!("{options:#?}")] {
            assert!(shown.contains("proof_key: Some(..)"), "{shown}");
            assert!(shown.contains("image_threads: 3"), "{shown}");
            assert!(
                !shown.contains("167") && !shown.to_lowercase().contains("a7"),
                "{shown}"
            );
        }
    }

    #[test]
    fn a_new_session_has_nothing_to_report() {
        let mut session = Session::new(Limits::default().with_node_budget(1));
        assert_eq!(session.limits().node_budget, Some(1));
        assert!(!session.violated());
        session.reset();
        assert_eq!(session.finish(), Status::Success);
        assert_ne!(Flow::Continue, Flow::Stop(Status::Violation));
    }

    #[test]
    fn options_default_to_a_plain_search() {
        let options = Options::default();
        assert_eq!(options.mode, Mode::Search);
        assert!(!options.write_predicate && options.verify_predicate.is_none());
    }
}
