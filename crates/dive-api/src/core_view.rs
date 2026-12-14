//! `VIEW` quotients to certify ([`dive_liveness::view`]): Core's captured
//! behavior graph on the temporal route, and an explicit quotient for the
//! safety route's action properties.

use dive_core::Heap;
use dive_explore::graph::{GraphSink, SourceRow, Step, Stopped};
use dive_liveness::view::{Original, Quotient};
use dive_runtime::budget::{EvaluationControl, Phase};
use dive_runtime::capture::CsrCapture;
use dive_runtime::{CheckOptions, Verdict};
use dive_value::Value;

use crate::core_native_graph::{NativeGraph, NativeSink};
use crate::core_native_values::NativeValues;

/// The safety search's behavior graph, captured for its `VIEW` certificate
/// ([`certify_safety`]). A stop of the run budget ends the search, as on
/// the temporal route. Any other failure of the capture, such as a state
/// value the native values do not represent, only drops the graph: the
/// search goes on, and the certificate rebuilds the classes instead.
pub(crate) struct ViewCapture<'m, 'c> {
    sink: NativeSink<'m, 'c>,
    /// The budget stop the capture reported.
    stop: Option<Verdict>,
    dropped: bool,
}

impl<'m, 'c> ViewCapture<'m, 'c> {
    pub(crate) fn new(sink: NativeSink<'m, 'c>) -> Self {
        Self {
            sink,
            stop: None,
            dropped: false,
        }
    }

    /// The result of a capture event: a budget stop ends the search, and
    /// any other failure drops the graph from then on.
    fn event<T>(&mut self, result: Result<T, Stopped>, dropped: T) -> Result<T, Stopped> {
        let Err(stopped) = result else {
            return result;
        };
        if let Some(verdict @ (Verdict::Stopped(_) | Verdict::BudgetMeasurement { .. })) =
            self.sink.take_error()
        {
            self.stop = Some(verdict);
            return Err(stopped);
        }
        self.dropped = true;
        Ok(dropped)
    }

    /// The captured graph and its values, `None` when the capture was
    /// dropped, or the budget stop that ended the search.
    pub(crate) fn finish(self) -> Result<Option<(NativeGraph, NativeValues<'m>)>, Verdict> {
        if let Some(verdict) = self.stop {
            return Err(verdict);
        }
        Ok((!self.dropped).then(|| self.sink.finish()))
    }
}

impl GraphSink for ViewCapture<'_, '_> {
    fn max_expansion_units(&self) -> usize {
        self.sink.max_expansion_units()
    }

    fn max_successors_per_unit(&self) -> u64 {
        self.sink.max_successors_per_unit()
    }

    fn emitted(&mut self, generated: u64, ordinal: Option<u64>) -> Result<(), Stopped> {
        if self.dropped {
            return Ok(());
        }
        let result = self.sink.emitted(generated, ordinal);
        self.event(result, ())
    }

    fn state(&mut self, heap: &mut Heap, step: Step<'_>) -> Result<(), Stopped> {
        if self.dropped {
            return Ok(());
        }
        let result = self.sink.state(heap, step);
        self.event(result, ())
    }

    fn stutter(&mut self, source: u64) -> Result<(), Stopped> {
        if self.dropped {
            return Ok(());
        }
        let result = self.sink.stutter(source);
        self.event(result, ())
    }

    fn source_row(&mut self, heap: &mut Heap, row: SourceRow<'_>) -> Result<(), Stopped> {
        if self.dropped {
            return Ok(());
        }
        let result = self.sink.source_row(heap, row);
        self.event(result, ())
    }

    fn level_done(&mut self, level: u64, stats: dive_explore::Stats) -> Result<bool, Stopped> {
        if self.dropped {
            return Ok(false);
        }
        let result = self.sink.level_done(level, stats);
        self.event(result, false)
    }
}

/// The classes of Core's captured graph, read through its native values.
struct NativeQuotient<'g, 'm> {
    graph: &'g NativeGraph,
    values: &'g mut NativeValues<'m>,
    csr: CsrCapture<'g>,
    control: &'g EvaluationControl,
}

impl NativeQuotient<'_, '_> {
    fn read(&mut self, row: usize) -> Result<Vec<Value>, String> {
        let vals = self
            .values
            .read_retained(self.graph, row, self.control)
            .map_err(|e| format!("{e:?}"))?;
        vals.iter()
            .cloned()
            .collect::<Option<Vec<Value>>>()
            .ok_or_else(|| "a state with an unassigned variable".to_owned())
    }
}

impl Quotient for NativeQuotient<'_, '_> {
    fn vertices(&self) -> usize {
        self.csr.state_count()
    }

    fn roots(&self) -> Vec<usize> {
        self.csr.roots().to_vec()
    }

    fn representative(&mut self, vertex: usize) -> Result<Vec<Value>, String> {
        let row = self
            .csr
            .representative_row(vertex)
            .ok_or_else(|| format!("class {vertex} has no representative"))?;
        self.read(row)
    }

    fn successors(&mut self, vertex: usize) -> Result<Vec<Original>, String> {
        let malformed = || format!("class {vertex} has a malformed row");
        let range = self.csr.outgoing_range(vertex).ok_or_else(malformed)?;
        let count = self.csr.original_count(vertex).ok_or_else(malformed)?;
        let mut out = Vec::with_capacity(count);
        for position in 0..count {
            let row = self
                .csr
                .original_row(vertex, position)
                .ok_or_else(malformed)?;
            let target = self
                .csr
                .target(range.start + position)
                .ok_or_else(malformed)?;
            let action = self
                .csr
                .original_action(vertex, position)
                .map(|a| a as usize);
            out.push(Original {
                action,
                state: self.read(row)?,
                target,
            });
        }
        Ok(out)
    }
}

/// Why temporal checking on Core's complete `VIEW` quotient is not exact,
/// or `Ok` when every class is certified, for `atoms` and, on every
/// generated step, for `steps`. A stop is the run budget's.
pub(crate) fn certify<'a>(
    model: &dive_model::Model,
    atoms: impl IntoIterator<Item = &'a dive_liveness::plan::PredicateAtom>,
    steps: &'a [dive_liveness::plan::PredicateAtom],
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    options: &CheckOptions,
    control: &std::sync::Arc<EvaluationControl>,
) -> Result<(), Result<String, Verdict>> {
    let csr = CsrCapture::checked_targets(graph.input(), graph.limits(), control).map_err(Err)?;
    let mut quotient = NativeQuotient {
        graph,
        values,
        csr,
        control,
    };
    certify_quotient(model, atoms, steps, &mut quotient, options, control)
}

/// [`certify`] by shifting ([`dive_liveness::view::shift`]): for a `VIEW`
/// that drops the common prefix of a function of sequences, which masking
/// cannot certify. `Ok` names the shifted variable.
pub(crate) fn certify_shift<'a>(
    model: &dive_model::Model,
    atoms: impl IntoIterator<Item = &'a dive_liveness::plan::PredicateAtom>,
    steps: &'a [dive_liveness::plan::PredicateAtom],
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    options: &CheckOptions,
    control: &std::sync::Arc<EvaluationControl>,
) -> Result<dive_liveness::view::shift::Shifted, Result<String, Verdict>> {
    let csr = CsrCapture::checked_targets(graph.input(), graph.limits(), control).map_err(Err)?;
    let mut quotient = NativeQuotient {
        graph,
        values,
        csr,
        control,
    };
    let mut shifted = None;
    let initial = crate::core_engine::view_initial_atoms(model);
    let mut atoms = Some(atoms);
    certify_with(model, options, control, &mut |stop| {
        let out = dive_liveness::view::shift::certify_shift(
            model,
            atoms.take().into_iter().flatten(),
            steps.iter(),
            &initial,
            &mut quotient,
            stop,
        );
        out.map(|s| shifted = Some(s))
    })?;
    shifted.ok_or_else(|| {
        Err(Verdict::InternalError {
            message: "a shifted VIEW certificate without its variable".into(),
        })
    })
}

/// Certifies `quotient` for `atoms`, and for `steps` on every generated
/// step ([`dive_liveness::view::certify_steps`]), under the run's budget
/// and control.
fn certify_quotient<'a>(
    model: &dive_model::Model,
    atoms: impl IntoIterator<Item = &'a dive_liveness::plan::PredicateAtom>,
    steps: &'a [dive_liveness::plan::PredicateAtom],
    quotient: &mut dyn Quotient,
    options: &CheckOptions,
    control: &std::sync::Arc<EvaluationControl>,
) -> Result<(), Result<String, Verdict>> {
    // The search checks a `PROPERTY`'s initial predicates only on the
    // initial states it keeps.
    let initial = crate::core_engine::view_initial_atoms(model);
    let mut atoms = Some(atoms);
    certify_with(model, options, control, &mut |stop| {
        let atoms = atoms.take().into_iter().flatten();
        dive_liveness::view::certify_steps(model, atoms, steps, &initial, quotient, stop)
    })
}

/// A certificate run with the run budget's stop.
type Certify<'c> =
    dyn FnMut(&mut dyn FnMut() -> bool) -> Result<(), dive_liveness::view::Uncertified> + 'c;

/// Runs `certify` under the run's budget and control.
fn certify_with(
    model: &dive_model::Model,
    options: &CheckOptions,
    control: &std::sync::Arc<EvaluationControl>,
    certify: &mut Certify<'_>,
) -> Result<(), Result<String, Verdict>> {
    let budget = &options.budget;
    let mut stopped = None;
    let mut stop = || match budget.poll() {
        Ok(None) => false,
        Ok(Some(exhausted)) => {
            stopped = Some(Verdict::Stopped(Box::new(
                exhausted.during(Phase::Temporal),
            )));
            true
        }
        Err(error) => {
            stopped = Some(Verdict::BudgetMeasurement { error });
            true
        }
    };
    // The run's control reaches the hidden evaluations, so a time limit or
    // cancellation stops them too.
    let certified = match control.enter(&model.evaluator) {
        Ok(_scope) => certify(&mut stop),
        Err(error) => {
            return Err(Err(Verdict::InternalError {
                message: format!("could not control the VIEW certificate: {error}"),
            }));
        }
    };
    match certified {
        Ok(()) => Ok(()),
        Err(dive_liveness::view::Uncertified::Stopped) => {
            // An interrupted hidden evaluation stops before `stop` has read
            // the budget; reading it again keeps an earlier verdict.
            stop();
            Err(Err(stopped.unwrap_or_else(|| Verdict::InternalError {
                message: "VIEW certificate stopped without a budget stop".into(),
            })))
        }
        Err(reason) => Err(Ok(reason.to_string())),
    }
}

/// Why checking `atoms` on the states a `VIEW` keeps is not exact, or `Ok`
/// when every class is certified for them (see [`dive_liveness::view`]).
/// When the safety search captured its graph
/// ([`crate::core_engine::view_safety_capture`]), its classes are certified
/// as they are, as on the temporal route. Otherwise the quotient is rebuilt
/// here, as the certificate reads it: a breadth-first search over the `VIEW` classes
/// with the bound model's evaluator, keeping the first state found in each
/// class. A class is expanded only when the certificate reaches it, so a
/// check that reads dropped data fails at the first class that shows it,
/// and its successors are dropped once read. The classes are the ones the
/// search already found, so the run's budget bounds them. A stop is the run
/// budget's.
///
/// The certificate holds for any choice of representatives: it proves that
/// every reachable state of a class gives each atom the value its
/// representative's matching step gives, so the states Core's search kept
/// agree with these.
pub(crate) fn certify_safety(
    model: &dive_model::Model,
    atoms: &[dive_liveness::plan::PredicateAtom],
    options: &CheckOptions,
    captured: Option<(&NativeGraph, &mut NativeValues<'_>)>,
) -> Result<(), Result<String, Verdict>> {
    let control = EvaluationControl::new(&options.budget, Phase::Temporal).map_err(|error| {
        Err(Verdict::InternalError {
            message: format!("could not control the VIEW certificate: {error}"),
        })
    })?;
    // Core checks safety atoms on every generated step, also on a step
    // that leaves the model (`dive_explore`'s `accept`).
    if let Some((graph, values)) = captured {
        let masked = certify(model, [], atoms, graph, values, options, &control);
        let Err(Ok(reason)) = masked else {
            return masked;
        };
        // A VIEW that drops the common prefix of a function of sequences is
        // certified by shifting instead (#1848).
        return match certify_shift(model, [], atoms, graph, values, options, &control) {
            Ok(_) => Ok(()),
            Err(Ok(why)) => Err(Ok(format!("{reason}; {why}"))),
            Err(stop) => Err(stop),
        };
    }
    let start = || -> Result<ExplicitQuotient<'_>, Result<String, Verdict>> {
        let _scope = control.enter(&model.evaluator).map_err(|error| {
            Err(Verdict::InternalError {
                message: format!("could not control the VIEW certificate: {error}"),
            })
        })?;
        ExplicitQuotient::start(model).map_err(|error| match control.verdict(&error) {
            Some(verdict) => Err(verdict),
            None => Ok(format!("rebuilding the VIEW classes: {}", error.message())),
        })
    };
    let masked = certify_quotient(model, &[], atoms, &mut start()?, options, &control);
    let Err(Ok(reason)) = masked else {
        return masked;
    };
    // A VIEW that drops the common prefix of a function of sequences is
    // certified by shifting instead (#1848).
    let mut quotient = start()?;
    let initial = crate::core_engine::view_initial_atoms(model);
    match certify_with(model, options, &control, &mut |stop| {
        dive_liveness::view::shift::certify_shift(
            model,
            std::iter::empty(),
            atoms,
            &initial,
            &mut quotient,
            stop,
        )
        .map(|_| ())
    }) {
        Err(Ok(why)) => Err(Ok(format!("{reason}; {why}"))),
        other => other,
    }
}

/// A `VIEW` quotient of the bound model, found breadth-first as it is read.
struct ExplicitQuotient<'m> {
    model: &'m dive_model::Model,
    view: &'m dive_model::Pred,
    /// The class of each `VIEW` value found.
    classes: std::collections::HashMap<Value, usize>,
    roots: Vec<usize>,
    reps: Vec<Vec<Value>>,
    /// The classes expanded so far, in class order.
    expanded: usize,
    /// The successors of the expanded classes not read yet, the first of
    /// them class `expanded - unread.len()`.
    unread: std::collections::VecDeque<Vec<Original>>,
}

impl<'m> ExplicitQuotient<'m> {
    /// The quotient with its initial classes.
    fn start(model: &'m dive_model::Model) -> Result<Self, dive_eval::EvalError> {
        let Some(view) = &model.view else {
            return Err(dive_eval::EvalError::bug("a VIEW quotient without a VIEW"));
        };
        #[allow(
            clippy::mutable_key_type,
            reason = "values are immutable; their cached hashes preserve semantic equality"
        )]
        let mut out = Self {
            model,
            view: &view.pred,
            classes: std::collections::HashMap::new(),
            roots: Vec::new(),
            reps: Vec::new(),
            expanded: 0,
            unread: std::collections::VecDeque::new(),
        };
        let initial = complete(|sink| model.evaluator.init_states(&model.init_actions, sink))?;
        for state in initial {
            if !in_model(model, None, &state)? {
                continue;
            }
            let c = out.class_of(state)?;
            if !out.roots.contains(&c) {
                out.roots.push(c);
            }
        }
        Ok(out)
    }

    /// The class of `state`, a new one with `state` as its representative
    /// when its `VIEW` value is new.
    fn class_of(&mut self, state: Vec<Value>) -> Result<usize, dive_eval::EvalError> {
        let st = dive_eval::St::state(state.iter().cloned().map(Some).collect());
        let key = self
            .model
            .evaluator
            .eval_scoped(&self.view.scope, self.view.expr, &st)?;
        if let Some(&c) = self.classes.get(&key) {
            return Ok(c);
        }
        self.classes.insert(key, self.reps.len());
        self.reps.push(state);
        Ok(self.reps.len() - 1)
    }

    /// Expands the classes up to `vertex`, in order.
    fn expand_to(&mut self, vertex: usize) -> Result<(), dive_eval::EvalError> {
        while self.expanded <= vertex && self.expanded < self.reps.len() {
            let s0 = self.reps[self.expanded].clone();
            let vals: dive_eval::next::StateVals =
                s0.iter().cloned().map(Some).collect::<Vec<_>>().into();
            let mut found = Vec::new();
            for (i, action) in self.model.actions.iter().enumerate() {
                let states =
                    complete(|sink| self.model.evaluator.next_states(action, &vals, 0, sink))?;
                for state in states {
                    if in_model(self.model, Some(&s0), &state)? {
                        let target = self.class_of(state.clone())?;
                        found.push(Original {
                            action: Some(i),
                            state,
                            target,
                        });
                    }
                }
            }
            self.unread.push_back(found);
            self.expanded += 1;
        }
        Ok(())
    }
}

/// Whether `s1`, reached from `s0` (none for an initial state), satisfies
/// the state and action constraints.
fn in_model(
    model: &dive_model::Model,
    s0: Option<&[Value]>,
    s1: &[Value],
) -> Result<bool, dive_eval::EvalError> {
    let holds = |pred: &dive_model::Pred, st: &dive_eval::St| match model.evaluator.eval_scoped(
        &pred.scope,
        pred.expr,
        st,
    )? {
        Value::Bool(b) => Ok(b),
        _ => Err(dive_eval::EvalError::bug(
            "a constraint that is not a Boolean",
        )),
    };
    let st = dive_eval::St::state(s1.iter().cloned().map(Some).collect());
    for c in &model.constraints {
        if !holds(&c.pred, &st)? {
            return Ok(false);
        }
    }
    if let Some(s0) = s0 {
        let st = dive_eval::St::action(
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

/// The complete states a generator emits.
fn complete(
    generate: impl FnOnce(
        &mut dyn FnMut(&dive_eval::next::Successor<'_>) -> dive_eval::next::Flow,
    ) -> Result<dive_eval::next::Outcome, dive_eval::next::NextError>,
) -> Result<Vec<Vec<Value>>, dive_eval::EvalError> {
    let mut states = Vec::new();
    let mut incomplete = false;
    generate(&mut |s: &dive_eval::next::Successor<'_>| {
        if let Some(state) = s.state.iter().cloned().collect::<Option<Vec<Value>>>() {
            states.push(state);
            dive_eval::next::Flow::Continue
        } else {
            incomplete = true;
            dive_eval::next::Flow::Stop
        }
    })
    .map_err(|e| e.error)?;
    if incomplete {
        return Err(dive_eval::EvalError::bug(
            "a state with an unassigned variable",
        ));
    }
    Ok(states)
}

impl Quotient for ExplicitQuotient<'_> {
    fn vertices(&self) -> usize {
        self.reps.len()
    }

    fn roots(&self) -> Vec<usize> {
        self.roots.clone()
    }

    fn representative(&mut self, vertex: usize) -> Result<Vec<Value>, String> {
        self.reps
            .get(vertex)
            .cloned()
            .ok_or_else(|| format!("class {vertex} has no representative"))
    }

    fn successors(&mut self, vertex: usize) -> Result<Vec<Original>, String> {
        self.expand_to(vertex)
            .map_err(|e| format!("rebuilding the VIEW classes: {}", e.message()))?;
        // The certificate reads each class's successors once, in order.
        let first = self.expanded - self.unread.len();
        if vertex < first || vertex >= self.expanded {
            return Err(format!("class {vertex} has no successors to read"));
        }
        for _ in first..vertex {
            self.unread.pop_front();
        }
        self.unread
            .pop_front()
            .ok_or_else(|| format!("class {vertex} has no successors"))
    }
}
