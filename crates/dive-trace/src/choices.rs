//! Finite source choices for fresh-runtime existential replay.
//!
//! Each complete attempt is rebound by Session. No failed attempt may lend
//! values, normalized caches, registers or atoms to its successor.
//!
//! **Recorded draws** (ADR 0162 §8). A simulation trace records the values
//! each step's random operators drew ([`crate::TraceDoc::draws`]) and those
//! start-up drew ([`crate::TraceDoc::startup_draws`]). They are untrusted
//! hints. A call first chooses among the step's recorded values that this
//! validator's own evaluation shows to be a possible result
//! ([`crate::draws::admits`]), from the one after the last used, then falls
//! back to the complete bounded enumeration below, which `RandomElement`
//! and a `RandomSubset` with few enough results have (any other call
//! refuses there); a start-up value
//! only moves the matching member to the front of that enumeration. The
//! search runs in two phases: the first offers only the admitted recorded
//! draws, so a wrong `\E` binding above a call is revisited before that
//! call's whole set is enumerated under it; if it finds no reproduction and
//! left any enumeration out, the second phase searches again with every
//! enumeration. A recorded value is never a result the arguments do not
//! admit, and the second phase keeps an exhausted search complete, so a
//! trace is invalid only when no admitted result of any call reproduces it.
//!
//! **A deadlock of a relation that draws.** The steps above ask whether some
//! choice reproduces a state. A deadlock asks that no successor exists, and
//! there a value offered to one call on one path and another value on the
//! next would prove nothing: a draw shared by two branches would get both.
//! So the last state's successors are generated once, by the evaluator's
//! own generator. Between [`Search::begin_ending`] and
//! [`Search::finish_ending`] a call takes no choice: the first call at a
//! place of the specification is given the next value the trace records
//! for the action being generated ([`crate::TraceDoc::ending_draws`]) when
//! [`crate::draws::admits`] shows the operator can return it, every later
//! call at that place is given the same value, and the generation fails
//! otherwise. The reference generator evaluates a `LET`-bound draw again
//! at each use where the checker draws it once, so the place, not the
//! evaluation, identifies a draw. A place has one value in the whole
//! expansion, not one per action: a draw two actions read may be one draw,
//! bound outside the disjunction they were split from, in a lazy value, a
//! deferred set or a definition. One admitted value per place is a
//! possible outcome of the expansion however its calls share draws; no
//! successor under it is the deadlock the checker reports.
//!
//! A place [`crate::draw_scope`] keys by its bindings (under `\E`/`\A`
//! over pure domains, or in a `RECURSIVE` operator applied to pure
//! arguments) has one value per binding instead. The generator's second
//! evaluation of a `LET` keeps the bindings and so the value; a new bound
//! value or recursion depth is a new draw. A call there whose bindings the
//! evaluator could not read refuses once the place has a keyed value.
//!
//! **A draw nothing announced.** Each check says beforehand whether the
//! expression it evaluates can draw ([`Search::seal`]). A random call made
//! while the search is sealed refuses the verdict: no purity test saw it,
//! so the check may have taken a route that is sound only without draws.

use std::collections::{HashMap, HashSet};
use std::sync::{Mutex, PoisonError};

use dive_eval::HostError;
use dive_ir::StdOp;
use dive_value::{Ctx, SetKind, Value};
use serde_json::Value as J;

pub(crate) const MAX_ATTEMPTS: usize = 65_536;
const MAX_CHOICES: usize = 256;
const MAX_DOMAIN: u64 = 65_536;
/// The most results of one `RandomSubset` call the search tries.
const MAX_SUBSETS: usize = 4_096;

#[derive(Debug, Default)]
pub(crate) struct Search(Mutex<Choices>);

#[derive(Debug, Default)]
struct Choices {
    path: Vec<usize>,
    visited: Vec<(usize, usize)>,
    refusal: Option<String>,
    hints: Vec<Value>,
    random: bool,
    /// The recorded draws of the step being checked, decoded.
    step: Vec<Value>,
    /// The position after the step's last recorded draw used.
    cursor: usize,
    /// Start-up draws in dive's JSON form, and the next one to match.
    startup: Vec<J>,
    startup_next: usize,
    /// No step's draws were offered since the attempt began: the source is
    /// still being bound.
    binding: bool,
    phase: Phase,
    /// The recorded draws of the last state's expansion per action, decoded.
    ending_draws: Vec<Vec<Value>>,
    /// The replay of the last state's expansion, while it runs.
    ending: Option<Replay>,
    /// The check being run was judged free of draws ([`Search::seal`]).
    sealed: bool,
}

/// The single generation of a claimed deadlock's successors.
#[derive(Debug, Default)]
struct Replay {
    /// The recorded draws per action.
    records: Vec<Vec<Value>>,
    /// The action being generated, once one is, and how many of its calls
    /// were made.
    action: Option<usize>,
    next: usize,
    /// Recorded values of generated actions that no call took.
    visited: usize,
    /// Random calls made in the whole expansion.
    calls: usize,
    /// A recorded value never given to a call.
    leftover: bool,
    /// Why a call had no usable recorded value.
    failure: Option<String>,
    /// The value given to each draw: its place and, for a place keyed by
    /// its bindings ([`crate::draw_scope`]), their values.
    assigned: HashMap<Draw, Value>,
    /// The keyed places some call gave a value by its bindings.
    keyed: HashSet<dive_ir::ExprId>,
    /// The places keyed by their bindings, and their binding slots.
    scopes: crate::draw_scope::Scopes,
    /// The places some call reached without its bindings.
    unkeyed: HashSet<dive_ir::ExprId>,
}

/// One draw of the expansion: a place, with its bindings when keyed.
type Draw = (dive_ir::ExprId, Option<Vec<Value>>);

/// The reason given when a random operator is applied by a check whose
/// expression no purity test found a draw in.
pub(crate) const UNFORESEEN_DRAW: &str = "a random draw in an expression the validator judged free of draws; its checks are sound only with every draw announced";

/// What the replay of a claimed deadlock's expansion consumed.
#[derive(Debug)]
pub(crate) struct Replayed {
    /// Random calls made.
    pub(crate) calls: usize,
    /// A recorded value was never given to a call.
    pub(crate) leftover: bool,
    /// Why a call had no usable recorded value.
    pub(crate) failure: Option<String>,
}

/// Which alternatives a call with admitted recorded draws offers.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
enum Phase {
    /// Only its admitted recorded draws.
    #[default]
    Recorded,
    /// The first phase left out some call's enumeration.
    RecordedNarrowed,
    /// Its admitted recorded draws, then the complete enumeration.
    Complete,
}

impl Search {
    pub(crate) fn rewind(&self) {
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        choices.visited.clear();
        choices.refusal = None;
        choices.hints.clear();
        choices.random = false;
        choices.step.clear();
        choices.cursor = 0;
        choices.startup_next = 0;
        choices.binding = true;
        choices.ending_draws.clear();
        choices.ending = None;
        choices.sealed = false;
    }

    /// Says whether the check about to run was judged free of draws. While
    /// `sealed`, a random call refuses the verdict ([`UNFORESEEN_DRAW`]).
    pub(crate) fn seal(&self, sealed: bool) {
        self.0.lock().unwrap_or_else(PoisonError::into_inner).sealed = sealed;
    }

    /// The recorded draws of the last state's expansion, for this attempt.
    pub(crate) fn set_ending_draws(&self, draws: Vec<Vec<Value>>) {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .ending_draws = draws;
    }

    /// Starts the single generation of the last state's successors: from
    /// here each random call is given its recorded value and nothing else.
    pub(crate) fn begin_ending(&self, scopes: crate::draw_scope::Scopes) {
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let records = std::mem::take(&mut choices.ending_draws);
        choices.binding = false;
        choices.sealed = false;
        choices.ending = Some(Replay {
            records,
            scopes,
            ..Replay::default()
        });
    }

    /// The binding slots that key the place `site` in the replay of a
    /// deadlock's expansion, if it is keyed.
    pub(crate) fn scope(&self, site: dive_ir::ExprId) -> Option<std::sync::Arc<[dive_ir::Slot]>> {
        let choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        choices.ending.as_ref()?.scopes.get(&site).cloned()
    }

    /// The generation moves to action `action`.
    pub(crate) fn ending_action(&self, action: usize) {
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(replay) = &mut choices.ending {
            replay.close_action();
            replay.action = Some(action);
            replay.next = 0;
        }
    }

    /// Random calls the generation has made so far.
    pub(crate) fn ending_calls(&self) -> usize {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .ending
            .as_ref()
            .map_or(0, |replay| replay.calls)
    }

    /// Ends the generation after `actions` actions and says what it consumed.
    pub(crate) fn finish_ending(&self, actions: usize) -> Replayed {
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let mut replay = choices.ending.take().unwrap_or_default();
        replay.close_action();
        // Every recorded value must have gone to a call of its own action.
        let recorded: usize = replay.records.iter().map(Vec::len).sum();
        Replayed {
            calls: replay.calls,
            leftover: replay.leftover
                || recorded != replay.visited
                || replay.records.len() > actions,
            failure: replay.failure,
        }
    }

    /// The start-up draws of the trace being validated, kept across
    /// attempts.
    pub(crate) fn set_startup(&self, draws: &[J]) {
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        choices.startup = draws.to_vec();
        choices.binding = true;
    }

    /// The recorded draws of the step now checked (none for a step without
    /// any); binding is over.
    pub(crate) fn set_step(&self, draws: Option<&[Value]>) {
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        choices.step = draws.map(<[Value]>::to_vec).unwrap_or_default();
        choices.cursor = 0;
        choices.binding = false;
    }

    /// Supplied scalars only prioritize actual domain elements. They are never
    /// answers or membership authority, and comparing them forces no value.
    pub(crate) fn prefer(&self, state: &crate::State) {
        self.0.lock().unwrap_or_else(PoisonError::into_inner).hints = state
            .iter()
            .flatten()
            .filter(|value| !matches!(value, Value::Set(_) | Value::Fcn(_)))
            .take(MAX_CHOICES)
            .cloned()
            .collect();
    }

    pub(crate) fn drew(&self) -> bool {
        self.0.lock().unwrap_or_else(PoisonError::into_inner).random
    }

    /// One of `count` elements of a set, trying `preferred` first.
    pub(crate) fn element(&self, count: usize, preferred: usize) -> Result<usize, HostError> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .select(count, preferred)
    }

    pub(crate) fn branch(&self, count: usize) -> Result<usize, HostError> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .select(count, 0)
    }

    pub(crate) fn refusal(&self) -> Option<String> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .refusal
            .clone()
    }

    pub(crate) fn refuse(&self, message: impl Into<String>) -> HostError {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .refuse(message.into())
    }

    /// Moves to the next unexplored path. When the first phase is
    /// exhausted after leaving out some call's enumeration, the search
    /// starts again from the first path with every enumeration offered, so
    /// an exhausted search is always a complete one.
    pub(crate) fn advance(&self) -> bool {
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        while let Some((choice, count)) = choices.visited.pop() {
            if choice + 1 < count {
                choices.path = choices.visited.iter().map(|&(index, _)| index).collect();
                choices.path.push(choice + 1);
                choices.visited.clear();
                return true;
            }
        }
        if choices.phase == Phase::RecordedNarrowed {
            choices.phase = Phase::Complete;
            choices.path.clear();
            return true;
        }
        false
    }

    /// A random operator applied at `site`, when the evaluator says where.
    pub(crate) fn random(
        &self,
        site: Option<dive_ir::ExprId>,
        op: StdOp,
        args: &[Value],
        ctx: Ctx,
    ) -> Result<Value, HostError> {
        self.random_bound(site, None, op, args, ctx)
    }

    /// [`Self::random`] with the values of the place's binding slots, when
    /// the evaluator could read them.
    pub(crate) fn random_bound(
        &self,
        site: Option<dive_ir::ExprId>,
        bindings: Option<&[Value]>,
        op: StdOp,
        args: &[Value],
        ctx: Ctx,
    ) -> Result<Value, HostError> {
        let (recorded, startup) = {
            let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
            choices.random = true;
            if let Some(replay) = &mut choices.ending {
                return replay.draw(site, bindings, op, args, ctx);
            }
            if choices.sealed {
                return Err(choices.refuse(format!("{}: {UNFORESEEN_DRAW}", op.qualified_name())));
            }
            let startup = if choices.binding {
                let hint = choices.startup.get(choices.startup_next).cloned();
                choices.startup_next += 1;
                hint
            } else {
                None
            };
            (choices.admitted(op, args, ctx), startup)
        };
        if !recorded.is_empty() {
            let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
            // In the second phase the last alternative is the complete
            // enumeration.
            let alternatives = if choices.phase == Phase::Complete {
                recorded.len() + 1
            } else {
                choices.phase = Phase::RecordedNarrowed;
                recorded.len()
            };
            let index = choices.select(alternatives, 0)?;
            if let Some((position, value)) = recorded.get(index) {
                choices.cursor = position + 1;
                return Ok(value.clone());
            }
        }
        self.random_inner(op, args, ctx, 0, startup.as_ref())
    }

    fn random_inner(
        &self,
        op: StdOp,
        args: &[Value],
        ctx: Ctx,
        depth: usize,
        startup: Option<&J>,
    ) -> Result<Value, HostError> {
        if depth >= MAX_CHOICES {
            return Err(self.refuse("independent random choice constructor depth"));
        }
        if op == StdOp::RandomizationRandomSubset && depth == 0 {
            return self.random_subset(args, ctx);
        }
        if op != StdOp::TlcRandomElement {
            return Err(self.refuse("independent finite choice operator"));
        }
        let [Value::Set(domain)] = args else {
            return Err(self.refuse("RandomElement relation requires a finite set"));
        };
        // Follow the native constructor algorithm, rather than enumerate every
        // function/record/product. In particular, an empty function domain must
        // not demand its range. Each recursive selection is still independently
        // checked against the actual component domain.
        if let Some((domain, range)) = domain.as_fcn_set() {
            let Value::Set(domain) = domain else {
                return Err(self.refuse("random function domain must be finite"));
            };
            self.bounded_domain(domain, ctx)?;
            let keys = domain
                .elements(ctx)
                .map_err(|error| self.refuse(format!("random function domain: {error}")))?;
            let mut pairs = Vec::with_capacity(keys.len());
            for key in keys.iter() {
                pairs.push((
                    key.clone(),
                    self.random_inner(op, std::slice::from_ref(range), ctx, depth + 1, None)?,
                ));
            }
            return Value::fcn(pairs, ctx)
                .map_err(|error| self.refuse(format!("random function value: {error}")));
        }
        if let Some(fields) = domain.as_rcd_set() {
            let mut record = Vec::with_capacity(fields.len());
            for (name, field) in fields {
                record.push((
                    name.clone(),
                    self.random_inner(op, std::slice::from_ref(field), ctx, depth + 1, None)?,
                ));
            }
            return Value::record(record, ctx)
                .map_err(|error| self.refuse(format!("random record value: {error}")));
        }
        if let Some(factors) = domain.as_product() {
            let mut tuple = Vec::with_capacity(factors.len());
            for factor in factors {
                tuple.push(self.random_inner(
                    op,
                    std::slice::from_ref(factor),
                    ctx,
                    depth + 1,
                    None,
                )?);
            }
            return Ok(Value::tuple(tuple));
        }
        if let Some((lo, hi)) = domain.as_interval() {
            let (Some(lo), Some(hi)) = (lo.to_i64(), hi.to_i64()) else {
                return Err(self.refuse("independent random interval requires i64 endpoints"));
            };
            let size = domain
                .size(ctx)
                .map_err(|error| self.refuse(format!("random interval size: {error}")))?;
            let count = usize::try_from(size)
                .map_err(|_| self.refuse("independent random interval cardinality"))?;
            if count == 0 {
                return Err(self.refuse("RandomElement relation has an empty interval"));
            }
            let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
            let preferred = choices.interval_preference(lo, hi, startup);
            let selected = choices.select(count, preferred)?;
            let value = i64::try_from(i128::from(lo) + selected as i128)
                .map_err(|_| choices.refuse("independent random interval offset".into()))?;
            return Ok(Value::Int(value));
        }
        // This proof operation bounds a complete domain. The producer may use
        // a cheaper recursive random algorithm for some larger symbolic sets;
        // refusing this proof never grants its result a success claim.
        let size = self.bounded_domain(domain, ctx)?;
        let elements = domain
            .elements(ctx)
            .map_err(|error| self.refuse(format!("random choice elements: {error}")))?;
        let mut choices = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if size == 0 || elements.is_empty() {
            return Err(choices.refuse("RandomElement relation has an empty domain".into()));
        }
        let preferred = choices.element_preference(&elements, startup, ctx);
        let index = choices.select(elements.len(), preferred)?;
        elements
            .get(index)
            .cloned()
            .ok_or_else(|| choices.refuse("independent random choice path/domain mismatch".into()))
    }

    /// One result of `RandomSubset(k, S)`: a subset of `S` with
    /// `min(k, Cardinality(S))` members. Every such subset is an
    /// alternative, so the call is complete when they number at most
    /// [`MAX_SUBSETS`]; with more, or with arguments TLC rejects, it refuses.
    fn random_subset(&self, args: &[Value], ctx: Ctx) -> Result<Value, HostError> {
        let [k, Value::Set(domain)] = args else {
            return Err(self.refuse("independent finite choice operator"));
        };
        let Some(k) = k
            .as_int()
            .and_then(|k| k.to_i64())
            .and_then(|k| usize::try_from(k).ok())
        else {
            return Err(self.refuse("RandomSubset relation requires a nonnegative size"));
        };
        self.bounded_domain(domain, ctx)?;
        let elements = domain
            .elements(ctx)
            .map_err(|error| self.refuse(format!("random subset elements: {error}")))?;
        let k = k.min(elements.len());
        let Some(count) = subsets(elements.len(), k) else {
            return Err(self.refuse("independent random subset bound"));
        };
        let mut index = self
            .0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .select(count, 0)?;
        // The subset at `index` in lexicographic order of positions.
        let mut members = Vec::with_capacity(k);
        for (position, element) in elements.iter().enumerate() {
            let needed = k - members.len();
            if needed == 0 {
                break;
            }
            let with = subsets(elements.len() - position - 1, needed - 1).unwrap_or(usize::MAX);
            if index < with {
                members.push(element.clone());
            } else {
                index -= with;
            }
        }
        Value::set(members, ctx)
            .map_err(|error| self.refuse(format!("random subset value: {error}")))
    }

    fn bounded_domain(&self, domain: &dive_value::Set, ctx: Ctx) -> Result<u64, HostError> {
        if domain.kind() == SetKind::Deferred {
            return Err(self.refuse("independent random choice deferred domain"));
        }
        match domain.size(ctx) {
            Ok(size) if size <= MAX_DOMAIN => Ok(size),
            Ok(_) => Err(self.refuse("independent random choice domain bound")),
            Err(error) => Err(self.refuse(format!("random choice domain: {error}"))),
        }
    }
}

impl Replay {
    /// The value of a call at `site`. The first call at a place takes the
    /// next recorded value of the current action, when the operator can
    /// return it. A later call at the same place, by any action, is given
    /// the same value again, which its own arguments must admit too: whether
    /// the two are one draw (a `LET`-bound draw used on two branches) or two
    /// is then immaterial, since equal results of two draws are a possible
    /// outcome. It consumes the next recorded value only when that is the
    /// same value. Anything else fails the generation.
    fn draw(
        &mut self,
        site: Option<dive_ir::ExprId>,
        bindings: Option<&[Value]>,
        op: StdOp,
        args: &[Value],
        ctx: Ctx,
    ) -> Result<Value, HostError> {
        let (action, call) = (self.action.unwrap_or(usize::MAX), self.next);
        self.calls += 1;
        let name = op.qualified_name();
        let recorded = self.records.get(action).and_then(|record| record.get(call));
        // A keyed place read without its bindings, or by both kinds of
        // call, may give one draw two values: refuse.
        let keyed = site.filter(|site| self.scopes.contains_key(site));
        let key: Option<Draw> = match (site, keyed, bindings) {
            (Some(site), Some(_), Some(values)) if !self.unkeyed.contains(&site) => {
                Some((site, Some(values.to_vec())))
            }
            (Some(site), Some(_), _) => {
                self.unkeyed.insert(site);
                if self.keyed.contains(&site) {
                    let message = self
                        .failure
                        .get_or_insert(format!(
                            "a {name} call is identified by its bound variables at one evaluation and by its place at another"
                        ))
                        .clone();
                    return Err(HostError { code: 0, message });
                }
                Some((site, None))
            }
            (Some(site), None, _) => Some((site, None)),
            (None, ..) => None,
        };
        let earlier = key.as_ref().and_then(|key| self.assigned.get(key));
        let failure = match (key, earlier, recorded) {
            (None, ..) => format!("the place of a {name} call is unknown"),
            (Some(_), Some(value), _) if !crate::draws::admits(op, args, value, ctx) => format!(
                "a {name} call cannot return the value recorded for an earlier call at the same place"
            ),
            (Some(_), Some(value), recorded) => {
                if recorded == Some(value) {
                    self.next += 1;
                }
                return Ok(value.clone());
            }
            (Some(key), None, Some(value)) if crate::draws::admits(op, args, value, ctx) => {
                self.next += 1;
                if key.1.is_some() {
                    self.keyed.insert(key.0);
                }
                self.assigned.insert(key, value.clone());
                return Ok(value.clone());
            }
            (Some(_), None, Some(_)) => {
                format!(
                    "recorded draw {call} of action {action} is not a result of this {name} call"
                )
            }
            (Some(_), None, None) => {
                format!("no recorded draw for {name} call {call} of action {action}")
            }
        };
        let message = self.failure.get_or_insert(failure).clone();
        Err(HostError { code: 0, message })
    }

    /// Counts the current action's recorded values that calls took, and
    /// notes any that none did.
    fn close_action(&mut self) {
        let Some(record) = self.action.and_then(|action| self.records.get(action)) else {
            return;
        };
        if record.len() > self.next {
            self.leftover = true;
        }
        self.visited += record.len().min(self.next);
    }
}

impl Choices {
    /// The offset in `lo..hi` to try first: the start-up draw, else a
    /// state scalar in the interval, else the first.
    fn interval_preference(&self, lo: i64, hi: i64, startup: Option<&J>) -> usize {
        let offset = |v: i64| {
            (lo <= v && v <= hi)
                .then(|| usize::try_from(i128::from(v) - i128::from(lo)).ok())
                .flatten()
        };
        startup
            .and_then(crate::value_json::int64)
            .and_then(offset)
            .or_else(|| {
                self.hints
                    .iter()
                    .find_map(|value| offset(value.as_int()?.to_i64()?))
            })
            .unwrap_or(0)
    }

    /// The element to try first: the start-up draw, else one equal to a
    /// state scalar, else the first.
    fn element_preference(&self, elements: &[Value], startup: Option<&J>, ctx: Ctx) -> usize {
        startup
            .and_then(|hint| {
                elements.iter().position(|value| {
                    crate::value_json::to_json(value, ctx).is_ok_and(|json| &json == hint)
                })
            })
            .or_else(|| {
                elements
                    .iter()
                    .position(|value| self.hints.iter().any(|hint| scalar_equal(value, hint)))
            })
            .unwrap_or(0)
    }

    /// The step's recorded draws that are possible results of `op` on
    /// `args` by this evaluation, starting after the last one used and
    /// without repeats, with their positions.
    fn admitted(&self, op: StdOp, args: &[Value], ctx: Ctx) -> Vec<(usize, Value)> {
        let n = self.step.len();
        let mut out: Vec<(usize, Value)> = Vec::new();
        for offset in 0..n {
            let position = (self.cursor + offset) % n;
            let value = &self.step[position];
            if out.iter().any(|(_, seen)| seen == value) {
                continue;
            }
            if crate::draws::admits(op, args, value, ctx) {
                out.push((position, value.clone()));
            }
        }
        out
    }

    fn select(&mut self, count: usize, preferred: usize) -> Result<usize, HostError> {
        // A single alternative is no choice point: nothing to revisit. Every
        // attempt of a phase skips it alike, so the path stays aligned.
        if count == 1 && preferred == 0 {
            return Ok(0);
        }
        if self.visited.len() >= MAX_CHOICES {
            return Err(self.refuse("independent random choice draw bound".into()));
        }
        let index = self.path.get(self.visited.len()).copied().unwrap_or(0);
        if index >= count || preferred >= count {
            return Err(self.refuse("independent random choice path/domain mismatch".into()));
        }
        self.visited.push((index, count));
        // Swap only enumeration positions. Every alternative is still visited
        // once; source predicates must independently accept the chosen element.
        Ok(if index == 0 {
            preferred
        } else if index == preferred {
            0
        } else {
            index
        })
    }
    fn refuse(&mut self, message: String) -> HostError {
        self.refusal.get_or_insert_with(|| message.clone());
        HostError { code: 0, message }
    }
}

/// The number of `k`-member subsets of an `n`-member set, when at most
/// [`MAX_SUBSETS`].
fn subsets(n: usize, k: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    let mut count: usize = 1;
    for i in 0..k.min(n - k) {
        // Exact: the running value is a binomial coefficient.
        count = count.checked_mul(n - i)? / (i + 1);
        if count > MAX_SUBSETS {
            return None;
        }
    }
    Some(count)
}

fn scalar_equal(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Bool(left), Value::Bool(right)) => left == right,
        (Value::Int(_) | Value::BigInt(_), Value::Int(_) | Value::BigInt(_)) => {
            left.as_int() == right.as_int()
        }
        (Value::Str(left), Value::Str(right)) | (Value::Model(left), Value::Model(right)) => {
            left.as_str() == right.as_str()
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{MAX_SUBSETS, Search, UNFORESEEN_DRAW, subsets};
    use dive_ir::StdOp;
    use dive_value::{Ctx, Value};

    /// A draw made by a check that was judged free of draws refuses the
    /// verdict, and keeps refusing it after the seal is lifted.
    #[test]
    fn a_draw_in_a_sealed_check_refuses_the_verdict() {
        let ctx = Ctx::dive();
        let set = Value::set_raw(vec![Value::Int(1), Value::Int(2)], ctx);
        let draw = |search: &Search| {
            search.random(
                None,
                StdOp::TlcRandomElement,
                std::slice::from_ref(&set),
                ctx,
            )
        };
        let search = Search::default();
        assert!(draw(&search).is_ok());
        assert_eq!(search.refusal(), None);
        search.seal(true);
        let sealed = draw(&search);
        assert!(
            sealed
                .as_ref()
                .is_err_and(|error| error.message.contains(UNFORESEEN_DRAW)),
            "{sealed:?}"
        );
        search.seal(false);
        assert!(
            search
                .refusal()
                .is_some_and(|why| why.contains(UNFORESEEN_DRAW))
        );
        // A new attempt starts unsealed and without the refusal.
        search.seal(true);
        search.rewind();
        assert_eq!(search.refusal(), None);
        assert!(draw(&search).is_ok());
    }

    #[test]
    fn subset_counts_are_binomials_up_to_the_bound() {
        assert_eq!(subsets(12, 2), Some(66));
        assert_eq!(subsets(5, 0), Some(1));
        assert_eq!(subsets(5, 5), Some(1));
        assert_eq!(subsets(3, 4), Some(0));
        assert_eq!(subsets(13, 6), Some(1716));
        assert_eq!(subsets(40, 3), None);
        assert_eq!(subsets(MAX_SUBSETS, 1), Some(MAX_SUBSETS));
        assert_eq!(subsets(MAX_SUBSETS + 1, 1), None);
        assert_eq!(subsets(usize::MAX, 2), None);
    }
}
