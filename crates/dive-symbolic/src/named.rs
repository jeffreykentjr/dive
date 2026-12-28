//! Named induction.
//!
//! Checks a named candidate for induction against the original bound
//! `Next`, action by action, and reports how many alternatives and
//! occurrences each action has: the `source-named-induction-v1`
//! certificate. The [`Induction`] dialect wraps the property dialect and
//! keeps out-of-layout guards until the inductive domain is known.
//!
//! The obligations, in the order they are discharged:
//!
//! 1. `initial safety`: every initial state satisfies the property;
//! 2. `initiation`: every initial state satisfies the candidate inside the
//!    layout;
//! 3. `safety implication`: every admitted candidate state satisfies the
//!    property;
//! 4. `complete finite destination layout`: no admitted candidate state
//!    has a successor outside the layout;
//! 5. per action root and alternative, `<action> destination safety` and
//!    `<action> preservation clause <i>` for each conjunct of the
//!    candidate, on the successors that stay inside the constraint.
//!
//! The first that fails is the refusal `undischarged <obligation>;
//! symbolic source valuation {...}`, with one state of the failure as
//! Python's `str` of its decoded values. With a proof key, the obligations
//! of step 5 go through an authenticated [`ObligationCache`] whose
//! namespace binds the candidate, the layout and the configuration.
//!
//! Ported from `scripts/symbolic/check_named_induction.py`
//! (`InductionModel`, `action_roots`, `verify`, `digest`, `canonical`).

use std::any::Any;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::sync::Arc;

use dive_ir::{Expr, ExprId, JunctionKind, OpRef, StdOp};
use num_bigint::BigUint;
use sha2::{Digest as _, Sha256};

use crate::bdd::{Bdd, Bit, Manager};
use crate::branches::{self, Call};
use crate::count::{self, Identities};
use crate::dialect::{self, Binder, Dialect, EmitBinding, EmitBranch, EmitChoice};
use crate::error::{Error, require};
use crate::eval;
use crate::eval::families::recursion;
use crate::formats;
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::model::{Assigned, Bits, Bound, Counts, Cx, Env, Path, Point, Types};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::property::model::{self as property, Property};
use crate::pyjson::{self, Json, Style};
use crate::pyrepr::{self, Key};
use crate::report::{Ending, Row};
use crate::seal::{CacheFile, Finished, ObligationCache};
use crate::value::{Atom, Value};
use crate::witness::{StateValues, Trace};

/// Refusal: the layout leaves a state variable out, so the property model
/// would project it as a counter.
pub const INCOMPLETE_LAYOUT: &str = "the layout must cover every original variable";

/// The text that follows the reason of an inconclusive named induction: the
/// state the BDD package happened to pick.
const VALUATION: &str = "; symbolic source valuation ";

/// The start of the refusal of a failed obligation.
pub const UNDISCHARGED: &str = "undischarged ";

/// Refusal: a function applied outside its domain.
pub const OUTSIDE_DOMAIN: &str = "index outside finite function domain";

/// Refusal: an application of something that is neither a function nor a
/// tuple indexed by an integer.
pub const NOT_INDEXABLE: &str = "expected a finite function or integer-indexed tuple";

/// Refusal: a tuple index beyond the tuple.
pub const TUPLE_INDEX: &str = "tuple index outside finite domain";

/// The names of one named-induction question.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Question<'a> {
    /// The source operator that declares the layout.
    pub layout: &'a str,
    /// The candidate inductive invariant.
    pub candidate: &'a str,
    /// The property to prove.
    pub property: &'a str,
}

/// The local obligation cache of a proof, as the caller found it.
#[derive(Clone, Copy, Debug)]
pub struct Cache<'a> {
    /// The proof key.
    pub key: &'a [u8],
    /// The module's stem: `Path(module).stem`.
    pub lineage: &'a str,
    /// The SHA-256 of the configuration's bytes, as lower-case hex.
    pub config_sha256: &'a str,
    /// What is at the cache path.
    pub file: CacheFile<'a>,
}

/// A proved candidate.
#[derive(Clone, Debug)]
pub struct Proof {
    /// The `source-named-induction-v1` certificate, without the
    /// `config_sha256` the caller adds.
    pub certificate: Row,
    /// The cache's counts and the file to publish.
    pub cache: Finished,
}

/// The named-induction dialect: the property dialect with `InductionModel`'s
/// three overrides.
///
/// - `layout_escape`: an enabled assignment that leaves the layout is not
///   refused; its sources join `invalid_sources`, which the
///   `complete finite destination layout` obligation then rules out on
///   the admitted states.
/// - `eval`: `t[i]` also indexes a tuple-valued scalar by an integer.
/// - `branches`: an `Integers` comparison is an action guard.
#[derive(Debug)]
pub struct Induction {
    inner: Property,
}

impl Induction {
    /// The dialect for a proof over `input` with the layout operator
    /// `layout`.
    #[must_use]
    pub fn new(input: &SymbolicInput, layout: &str) -> Self {
        Self {
            inner: Property::new(input, Some(layout), None),
        }
    }

    /// The named-induction dialect of `bound`, when it was bound by one.
    #[must_use]
    pub fn of(bound: &Bound) -> Option<&Self> {
        bound.dialect.as_any().downcast_ref::<Self>()
    }

    /// The property dialect it wraps.
    #[must_use]
    pub fn property(&self) -> &Property {
        &self.inner
    }

    /// `t[i]` where `t` is a function or a scalar whose alternatives are
    /// tuples.
    fn apply(
        cx: &mut Cx<'_>,
        fcn: ExprId,
        arg: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Value, Error> {
        if let Some(function) = recursion::named(cx, fcn, env)? {
            let argument = eval::eval(cx, arg, env, assigned)?;
            return recursion::apply(cx, &function, &argument, assigned);
        }
        let value = eval::eval(cx, fcn, env, assigned)?;
        let argument = eval::eval(cx, arg, env, assigned)?;
        // A sequence, and an index that depends on the state, are applied as
        // on every other route. The refusals below are a ground index's.
        let shared = match &value {
            Value::Sequence(_) => true,
            Value::Function(_) if matches!(argument, Value::Function(_)) => true,
            Value::Function(_) | Value::Atom(_) => {
                ops::live_alternatives(cx, &argument, eval::core::SPARE_INDEX)?.is_some()
            }
            _ => false,
        };
        if shared {
            return eval::core::apply_value(cx, value, &argument);
        }
        let key = ops::key(cx, &argument)?;
        if let Value::Function(function) = &value {
            return function
                .0
                .get(&key)
                .cloned()
                .ok_or_else(|| Error::refusal(OUTSIDE_DOMAIN));
        }
        // An index outside 64 bits is an integer no tuple has a position for.
        let (Value::Atom(atom), Some(index)) = (
            &value,
            match &key {
                Key::Int(index) => Some(usize::try_from(*index).ok()),
                Key::BigInt(_) => Some(None),
                _ => None,
            },
        ) else {
            return Err(Error::refusal(NOT_INDEXABLE));
        };
        let mut result: OrderedMap<Key, Bdd> = OrderedMap::new();
        for (item, guard) in atom.0.iter() {
            if cx.manager.is_false(guard) {
                continue;
            }
            let member = match item {
                Key::Tuple(items) => index
                    .and_then(|position| position.checked_sub(1))
                    .and_then(|position| items.get(position)),
                _ => None,
            }
            .ok_or_else(|| Error::refusal(TUPLE_INDEX))?;
            let joined = match result.get(member) {
                Some(before) => cx.manager.or(before, guard)?,
                None => guard.clone(),
            };
            result.insert(member.clone(), joined);
        }
        Ok(Atom(result).into())
    }
}

impl Dialect for Induction {
    fn defers_partials(&self) -> bool {
        true
    }

    fn kind(&self) -> &'static str {
        "induction"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn cluster_record_fields(&self) -> bool {
        self.inner.cluster_record_fields()
    }

    fn cache_mark(&self) -> usize {
        self.inner.cache_mark()
    }

    fn cache_rewind(&self, mark: usize) {
        self.inner.cache_rewind(mark);
    }

    fn admits_unbound_constants(&self) -> bool {
        self.inner.admits_unbound_constants()
    }

    fn pair_exclusion(&self) -> bool {
        self.inner.pair_exclusion()
    }

    fn same(&self, cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Option<Bdd>, Error> {
        self.inner.same(cx, left, right)
    }

    fn layout_expression(&self, cx: &mut Cx<'_>, name: &str) -> Result<Option<ExprId>, Error> {
        self.inner.layout_expression(cx, name)
    }

    fn layout_types(&self, cx: &mut Cx<'_>, name: Option<&str>) -> Result<Option<Types>, Error> {
        self.inner.layout_types(cx, name)
    }

    fn complete_layout(&self, cx: &mut Cx<'_>, found: &mut Types) -> Result<bool, Error> {
        self.inner.complete_layout(cx, found)
    }

    fn layout_escape(
        &self,
        cx: &mut Cx<'_>,
        path: &Path,
        outside: &OrderedMap<Key, Bdd>,
        guard: Option<&Bdd>,
        reason: &'static str,
    ) -> Result<bool, Error> {
        let Some(guard) = guard.filter(|_| !cx.model.reading_init) else {
            return self.inner.layout_escape(cx, path, outside, guard, reason);
        };
        if !outside.is_empty() {
            let invalid = cx.manager.any(outside.values())?;
            let emitted = cx.manager.and(guard, &invalid)?;
            cx.model.add_invalid(cx.manager, &emitted)?;
        }
        Ok(true)
    }

    fn eval(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        if let Expr::FcnApply { fcn, arg } = &eval::node(cx.ir, expr)?.expr {
            return Self::apply(cx, *fcn, *arg, env, assigned).map(Some);
        }
        self.inner.eval(cx, expr, env, assigned)
    }

    fn branches(
        &self,
        cx: &mut Cx<'_>,
        call: &Call<'_>,
        emit: &mut EmitBranch<'_>,
    ) -> Result<bool, Error> {
        if let Expr::Apply {
            callee:
                OpRef::Std(
                    StdOp::IntegersLt | StdOp::IntegersLeq | StdOp::IntegersGt | StdOp::IntegersGeq,
                ),
            ..
        } = &eval::node(cx.ir, call.expr)?.expr
        {
            if !cx.manager.is_false(&call.guard) {
                let value = branches::formula(cx, call)?;
                let holds = dialect::boolean(cx, &value)?;
                let active = cx.manager.and(&call.guard, &holds)?;
                emit(cx, active, call.assigned)?;
            }
            return Ok(true);
        }
        self.inner.branches(cx, call, emit)
    }

    fn encode(
        &self,
        cx: &mut Cx<'_>,
        assigned: &Assigned,
        guard: Option<&Bdd>,
    ) -> Result<Option<Bits>, Error> {
        self.inner.encode(cx, assigned, guard)
    }

    fn member_domain(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        self.inner.member_domain(cx, expr, env, assigned)
    }

    fn initial_choices(
        &self,
        cx: &mut Cx<'_>,
        domain: &Value,
        emit: &mut EmitChoice<'_>,
    ) -> Result<bool, Error> {
        self.inner.initial_choices(cx, domain, emit)
    }

    fn bindings(
        &self,
        cx: &mut Cx<'_>,
        binder: &Binder<'_>,
        env: &Env,
        assigned: &Assigned,
        emit: &mut EmitBinding<'_>,
    ) -> Result<bool, Error> {
        self.inner.bindings(cx, binder, env, assigned, emit)
    }

    fn static_set(&self, cx: &mut Cx<'_>, value: &Value) -> Result<Option<Vec<Key>>, Error> {
        self.inner.static_set(cx, value)
    }

    fn boolean(&self, cx: &mut Cx<'_>, value: &Value) -> Result<Option<Bdd>, Error> {
        self.inner.boolean(cx, value)
    }

    fn record_initial(&self, cx: &mut Cx<'_>, cube: &Bdd) -> Result<bool, Error> {
        self.inner.record_initial(cx, cube)
    }

    fn build_initial(&self, cx: &mut Cx<'_>, init: ExprId) -> Result<bool, Error> {
        self.inner.build_initial(cx, init)
    }

    fn decode(&self, cx: &mut Cx<'_>, point: &Point) -> Result<Option<StateValues>, Error> {
        self.inner.decode(cx, point)
    }

    fn witness(
        &self,
        cx: &mut Cx<'_>,
        layers: &[Bdd],
        target: &Bdd,
        ending: &Ending,
    ) -> Result<Option<Trace>, Error> {
        self.inner.witness(cx, layers, target, ending)
    }

    fn counts(
        &self,
        cx: &mut Cx<'_>,
        states: &Bdd,
        symmetry: bool,
        initial_generated: &BigUint,
    ) -> Result<Option<Counts>, Error> {
        self.inner.counts(cx, states, symmetry, initial_generated)
    }

    fn same_encoding_and_admission(
        &self,
        cx: &mut Cx<'_>,
        other: &Bound,
    ) -> Result<Option<bool>, Error> {
        self.inner.same_encoding_and_admission(cx, other)
    }
}

/// `value` as the engine's JSON, as `json.loads` reads the text
/// `serde_json` writes for it.
fn from_serde(value: &serde_json::Value) -> Json {
    crate::pyjson::from_serde(value)
}

/// The document `input` is, as the Python engine reads it from the
/// exporter.
fn document(input: &SymbolicInput) -> Result<Json, Error> {
    let value = serde_json::to_value(input)
        .map_err(|error| Error::Bug(format!("the document does not serialize: {error}")))?;
    Ok(from_serde(&value))
}

/// `check_named_induction.canonical`: the bytes of `json.dumps(value,
/// separators=(",", ":"), sort_keys=True, allow_nan=False)`.
///
/// ```
/// use dive_symbolic::{named, Json};
///
/// let value = Json::object([("b", Json::from(1_u64)), ("a", Json::Bool(true))]);
/// assert_eq!(named::canonical(&value)?, br#"{"a":true,"b":1}"#);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// A refusal for a float that is not finite, as Python's `ValueError`
/// words it.
pub fn canonical(value: &Json) -> Result<Vec<u8>, Error> {
    pyjson::dumps_with(value, Style::CANONICAL).map(String::into_bytes)
}

/// The lower-case hex SHA-256 of `bytes`.
fn sha256(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        // Writing to a String cannot fail.
        let _ = write!(text, "{byte:02x}");
    }
    text
}

/// `check_named_induction.digest`: the SHA-256 of the canonical document
/// without the display names of its files, which change when a client
/// moves the checked input. File order, module identity, source bytes and
/// every IR edge are kept.
fn digest_document(document: &Json) -> Result<String, Error> {
    let mut bound = document.clone();
    if let Json::Object(members) = &mut bound
        && let Some(Json::Object(ir)) = members.get_mut(&"ir".to_owned())
        && let Some(Json::Array(files)) = ir.get_mut(&"files".to_owned())
    {
        for file in files {
            if let Json::Object(fields) = file {
                fields.remove(&"display".to_owned());
            }
        }
    }
    Ok(sha256(&canonical(&bound)?))
}

/// The `input_sha256` of a certificate for `input`.
///
/// # Errors
///
/// [`Error::Bug`] if the document does not serialize.
pub fn input_sha256(input: &SymbolicInput) -> Result<String, Error> {
    digest_document(&document(input)?)
}

/// Python's `str` of a decoded value: `None`, `True`, integers, quoted
/// strings, `[...]` lists and `{'k': v}` dicts.
fn python_str(value: &Json, out: &mut String) {
    match value {
        Json::Null => out.push_str("None"),
        Json::Bool(true) => out.push_str("True"),
        Json::Bool(false) => out.push_str("False"),
        Json::Int(number) => {
            let _ = write!(out, "{number}");
        }
        Json::Float(number) => out.push_str(&pyjson::float_repr(*number)),
        Json::Str(text) => text_repr(text, out),
        Json::Array(items) => {
            out.push('[');
            for (position, item) in items.iter().enumerate() {
                if position > 0 {
                    out.push_str(", ");
                }
                python_str(item, out);
            }
            out.push(']');
        }
        Json::Object(members) => {
            out.push('{');
            for (position, (key, member)) in members.iter().enumerate() {
                if position > 0 {
                    out.push_str(", ");
                }
                text_repr(key, out);
                out.push_str(": ");
                python_str(member, out);
            }
            out.push('}');
        }
    }
}

/// `repr` of a string, or its JSON literal where `pyrepr` does not write
/// one (text beyond Latin-1).
fn text_repr(text: &str, out: &mut String) {
    match pyrepr::str_repr(text) {
        Ok(quoted) => out.push_str(&quoted),
        Err(_) => out.push_str(&pyjson::string(text)),
    }
}

/// Which premise failed. These are proof obligations, not necessarily
/// counterexamples reachable from the configured initial predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obligation {
    /// An initial state violates the property directly.
    InitialSafety,
    /// An initial state is outside the candidate.
    Initiation,
    /// An admitted candidate state violates the property.
    Implication,
    /// An admitted candidate state leaves the candidate on an admitted step.
    Consecution,
    /// A step from an admitted candidate state violates the property.
    DestinationSafety,
}

/// An untrusted valuation or step. The caller must check it independently.
#[derive(Clone, Debug)]
pub struct Failure {
    /// The failed premise.
    pub obligation: Obligation,
    /// The name and zero-based ordinal of the selected root of Next.
    pub action: Option<(String, usize)>,
    /// The original state variable names in the concrete states.
    pub variables: Vec<String>,
    /// Source, followed by destination for a step.
    pub states: Vec<crate::witness::StateValues>,
}

struct Step<'a> {
    action: &'a str,
    ordinal: usize,
    updated: &'a [(Bit, Bdd)],
}

type Capture<'a> = Option<&'a mut Option<Failure>>;

fn discharge(
    cx: &mut Cx<'_>,
    bad: &Bdd,
    obligation: &str,
    capture: Capture<'_>,
    kind: Obligation,
    step: Option<Step<'_>>,
) -> Result<(), Error> {
    if cx.manager.is_false(bad) {
        return Ok(());
    }
    let bits: Vec<Bit> = cx.model.variables().collect();
    let point = cx
        .manager
        .pick(bad, &bits)?
        .ok_or_else(|| Error::Bug("an empty set of states to pick from".to_owned()))?;
    let state = dialect::decode(cx, &point)?;
    let mut text = format!("{UNDISCHARGED}{obligation}{VALUATION}");
    if let Some(slot) = capture {
        let mut states = vec![state.clone()];
        let mut action = None;
        if let Some(step) = step {
            let literals: Vec<_> = bits.iter().copied().zip(point.iter().copied()).collect();
            let mut destination = point;
            for &(bit, ref value) in step.updated {
                let flag = cx.manager.restrict(value, &literals)?;
                require(
                    cx.manager.is_true(&flag) || cx.manager.is_false(&flag),
                    "a non-ground induction update",
                )?;
                let index = bits
                    .iter()
                    .position(|b| *b == bit)
                    .ok_or_else(|| Error::Bug("missing induction bit".to_owned()))?;
                destination[index] = cx.manager.is_true(&flag);
            }
            states.push(dialect::decode(cx, &destination)?);
            action = Some((step.action.to_owned(), step.ordinal));
        }
        *slot = Some(Failure {
            obligation: kind,
            variables: cx.model.names.clone(),
            action,
            states,
        });
    }
    python_str(&Json::Object(state), &mut text);
    Err(Error::refusal(text))
}

/// The name of the current-state copy of `bit`.
fn bit_name(manager: &Manager, bit: Bit) -> Result<String, Error> {
    manager
        .name(bit.current())
        .map(str::to_owned)
        .ok_or_else(|| Error::Bug("a state bit without a name".to_owned()))
}

/// The layout as the cache namespace lists it: `[path, bit names,
/// choices]` per field, in allocation order.
fn layout_rows(cx: &Cx<'_>) -> Result<Json, Error> {
    let mut rows = Vec::with_capacity(cx.model.layout.len());
    for (path, leaf) in cx.model.layout.iter() {
        let mut names = Vec::with_capacity(leaf.bits.len());
        for &bit in &leaf.bits {
            names.push(Json::from(bit_name(cx.manager, bit)?));
        }
        let choices = leaf.choices.as_ref().map_or(Json::Null, |keys| {
            Json::Array(keys.iter().map(Key::to_json).collect())
        });
        rows.push(Json::Array(vec![
            Json::Array(path.iter().map(Key::to_json).collect()),
            Json::Array(names),
            choices,
        ]));
    }
    Ok(Json::Array(rows))
}

/// The action roots of `Next`: one per disjunct of a top-level `\/`,
/// named after the operator it uses or `Next[i]`; else `Next` itself.
fn action_roots(cx: &Cx<'_>) -> Result<Vec<(String, ExprId)>, Error> {
    let next = cx.model.doc.next;
    let Expr::Junction {
        kind: JunctionKind::Or,
        items,
        ..
    } = &eval::node(cx.ir, next)?.expr
    else {
        return Ok(vec![("Next".to_owned(), next)]);
    };
    let mut roots = Vec::with_capacity(items.len());
    for &item in items {
        let name = match &eval::node(cx.ir, item)?.expr {
            Expr::Def(def) => cx
                .ir
                .defs()
                .get(def.index())
                .ok_or_else(|| Error::Bug("a definition outside the specification".to_owned()))?
                .name
                .clone(),
            _ => format!("Next[{}]", roots.len() + 1),
        };
        roots.push((name, item));
    }
    Ok(roots)
}

/// What the cache keys of step 5 are built from.
struct Keys {
    identities: Identities,
}

impl Keys {
    fn hex(&mut self, cx: &mut Cx<'_>, root: &Bdd) -> Result<Json, Error> {
        Ok(Json::from(self.identities.hex(cx.manager, root)?))
    }

    /// `term_key`: the term and the updates of the bits it reads.
    fn term(&mut self, cx: &mut Cx<'_>, term: &Bdd, updated: &[(Bit, Bdd)]) -> Result<Json, Error> {
        let used: BTreeSet<_> = cx.manager.support(term)?.into_iter().collect();
        let mut reads = Vec::new();
        for (bit, value) in updated {
            if used.contains(&bit.current()) {
                reads.push((bit_name(cx.manager, *bit)?, value.clone()));
            }
        }
        reads.sort_by(|left, right| left.0.cmp(&right.0));
        let mut pairs = Vec::with_capacity(reads.len());
        for (name, value) in reads {
            pairs.push(Json::Array(vec![Json::from(name), self.hex(cx, &value)?]));
        }
        Ok(Json::Array(vec![self.hex(cx, term)?, Json::Array(pairs)]))
    }
}

/// One obligation of step 5: `precondition` implies `term` after
/// `updated`, through the cache.
#[allow(
    clippy::too_many_arguments,
    reason = "preserve's closure over verify's locals, as parameters"
)]
fn preserve(
    cx: &mut Cx<'_>,
    cache: &mut ObligationCache,
    keys: &mut Keys,
    precondition: &Bdd,
    precondition_key: &Json,
    updated: &[(Bit, Bdd)],
    term: &Bdd,
    obligation: &str,
    capture: Capture<'_>,
    kind: Obligation,
    action: (&str, usize),
) -> Result<(), Error> {
    let premises = if cache.active() {
        Json::Array(vec![
            precondition_key.clone(),
            keys.term(cx, term, updated)?,
        ])
    } else {
        Json::Null
    };
    let mut bad = None;
    let holds = cache.unsat(&premises, false, || {
        let after = cx.manager.compose(term, updated)?;
        let broken = cx.manager.not(&after)?;
        let found = cx.manager.and(precondition, &broken)?;
        let holds = cx.manager.is_false(&found);
        bad = Some(found);
        Ok(holds)
    })?;
    if holds {
        return Ok(());
    }
    // The cache keeps no failed answer, so a failure was just discharged.
    let Some(bad) = bad else {
        return Err(Error::Bug(
            "a failed obligation without its states".to_owned(),
        ));
    };
    discharge(
        cx,
        &bad,
        obligation,
        capture,
        kind,
        Some(Step {
            action: action.0,
            ordinal: action.1,
            updated,
        }),
    )
}

/// The certificate's row of one action root.
struct ActionRow {
    alternatives: u64,
    occurrences: BigUint,
    outside_constraint: BigUint,
}

/// The `source-named-induction-v1` certificate of `question`, without a
/// cache: `check_named_induction.verify`.
///
/// # Errors
///
/// As [`prove`].
pub fn verify(
    manager: &mut Manager,
    input: &SymbolicInput,
    question: &Question<'_>,
    limits: &Limits,
) -> Result<Row, Error> {
    prove(manager, input, question, None, limits).map(|proof| proof.certificate)
}

/// Proves `question` and returns its certificate and the cache's counts:
/// `check_named_induction.verify`. Without `cache`, or without a key, every
/// obligation is discharged and nothing is kept.
///
/// # Errors
///
/// The bind's refusals (`expected one configured invariant named <p>`,
/// `expected one source layout operator named <l>`, ...), the refusal
/// [`INCOMPLETE_LAYOUT`], the evaluation refusals of the candidate, the
/// refusal `undischarged <obligation>; symbolic source valuation {...}` of
/// the first obligation that fails, or a stop.
pub fn prove(
    manager: &mut Manager,
    input: &SymbolicInput,
    question: &Question<'_>,
    cache: Option<&Cache<'_>>,
    limits: &Limits,
) -> Result<Proof, Error> {
    run(manager, input, question, cache, limits, None)
}

/// Attempt the same proof as [`prove`] without a cache. On failure
/// return a candidate state or step when a concrete premise fails.
///
/// # Errors
///
/// The refusals and stops of [`prove`] and failure to decode the step.
///
/// ```no_run
/// # fn example(manager:&mut dive_symbolic::bdd::Manager,input:&dive_symbolic::SymbolicInput,
/// # question:&dive_symbolic::named::Question<'_>, limits:&dive_symbolic::Limits)
/// # -> Result<(), dive_symbolic::Error> {
/// let result=dive_symbolic::named::diagnose(manager,input,question,limits)?;
/// # let _ = result;
/// # Ok(())
/// # }
/// ```
pub fn diagnose(
    manager: &mut Manager,
    input: &SymbolicInput,
    question: &Question<'_>,
    limits: &Limits,
) -> Result<Result<Proof, Failure>, Error> {
    let mut failure = None;
    match run(manager, input, question, None, limits, Some(&mut failure)) {
        Ok(proof) => Ok(Ok(proof)),
        Err(error) => failure.map(Err).ok_or(error),
    }
}

fn run(
    manager: &mut Manager,
    input: &SymbolicInput,
    question: &Question<'_>,
    cache: Option<&Cache<'_>>,
    limits: &Limits,
    capture: Capture<'_>,
) -> Result<Proof, Error> {
    let dialect = Box::new(Induction::new(input, question.layout));
    let mut bound = property::bind(
        manager,
        input,
        Some(question.layout),
        question.property,
        dialect,
        limits,
    )?;
    let ir = Arc::clone(&bound.model.doc.ir);
    let Bound { model, dialect } = &mut bound;
    let counters_empty = dialect
        .as_any()
        .downcast_ref::<Induction>()
        .is_some_and(|induction| induction.inner.counters().is_empty());
    let mut cx = Cx::new(&ir, manager, model, &**dialect, limits);
    require(counters_empty, INCOMPLETE_LAYOUT)?;
    certify(&mut cx, input, question, cache, capture)
}

/// The bit patterns that encode a value in every field.
pub(crate) fn encoded(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
    let mut outside = Vec::new();
    let fields: Vec<(Vec<Bit>, Vec<Key>)> = cx
        .model
        .layout
        .values()
        .filter_map(|leaf| Some((leaf.bits.clone(), leaf.choices.clone()?)))
        .collect();
    for (bits, choices) in fields {
        let mut currents = Vec::with_capacity(bits.len());
        for bit in bits {
            currents.push(cx.manager.current(bit)?);
        }
        for (code, key) in choices.iter().enumerate() {
            if key.is_padding() {
                let code = u64::try_from(code)
                    .map_err(|_| Error::Bug("a layout code beyond 2^64".to_owned()))?;
                let spare = cx.manager.encoding(&currents, code)?;
                outside.push(cx.manager.not(&spare)?);
            }
        }
    }
    cx.manager.conjunction(&outside)
}

/// The obligations of a bound model.
#[allow(
    clippy::too_many_lines,
    reason = "one function, step for step with check_named_induction.verify"
)]
fn certify(
    cx: &mut Cx<'_>,
    input: &SymbolicInput,
    question: &Question<'_>,
    cache: Option<&Cache<'_>>,
    mut capture: Capture<'_>,
) -> Result<Proof, Error> {
    let env = Env::default();
    let unassigned = Assigned::new();
    let expr = dialect::layout_expression(cx, question.candidate)?;
    let parts: Vec<ExprId> = match &eval::node(cx.ir, expr)?.expr {
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => items.to_vec(),
        _ => vec![expr],
    };
    let domain = encoded(cx)?;
    // TLC reads a conjunct only where the ones before it hold, so a partial
    // operator that fails elsewhere is not an error.
    let mut clauses = Vec::with_capacity(parts.len());
    let mut read = domain.clone();
    for part in parts {
        let clause = ops::narrowed(cx, &read, |cx| {
            let value = eval::eval(cx, part, &env, &unassigned)?;
            dialect::boolean(cx, &value)
        })?;
        read = cx.manager.and(&read, &clause)?;
        clauses.push(clause);
    }
    let predicate = cx.manager.conjunction(&clauses)?;
    let candidate_domain = cx.manager.and(&predicate, &domain)?;
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(&candidate_domain, &constraint)?;
    // The candidate and the target are read in every legal state, and the
    // candidate's admitted states take every action.
    cx.model.check_invariant_partials(cx.manager, &domain)?;
    cx.model.check_action_partials(cx.manager, &admitted)?;
    let target = cx
        .model
        .properties
        .first()
        .map(|(_, predicate)| predicate.clone())
        .ok_or_else(|| Error::Bug("a property proof without its property".to_owned()))?;
    let initial = cx.model.initial.clone();

    let unsafe_target = cx.manager.not(&target)?;
    let bad = cx.manager.and(&initial, &unsafe_target)?;
    discharge(
        cx,
        &bad,
        "initial safety",
        capture.as_deref_mut(),
        Obligation::InitialSafety,
        None,
    )?;
    let outside_candidate = cx.manager.not(&candidate_domain)?;
    let bad = cx.manager.and(&initial, &outside_candidate)?;
    discharge(
        cx,
        &bad,
        "initiation",
        capture.as_deref_mut(),
        Obligation::Initiation,
        None,
    )?;
    let bad = cx.manager.and(&admitted, &unsafe_target)?;
    discharge(
        cx,
        &bad,
        "safety implication",
        capture.as_deref_mut(),
        Obligation::Implication,
        None,
    )?;
    let invalid = cx.model.invalid_union(cx.manager)?;
    let bad = cx.manager.and(&admitted, &invalid)?;
    discharge(
        cx,
        &bad,
        "complete finite destination layout",
        None,
        Obligation::Consecution,
        None,
    )?;

    let document = document(input)?;
    let input_sha256 = digest_document(&document)?;
    let mut cache = match cache {
        Some(cache) => {
            let member = |name: &str| document.get(name).cloned().unwrap_or(Json::Null);
            let namespace = Json::Array(vec![
                Json::from("bdd-v1"),
                Json::from(cache.lineage),
                Json::from(cache.config_sha256),
                Json::from(question.layout),
                Json::from(question.candidate),
                Json::from(question.property),
                member("constants"),
                member("overrides"),
                member("profile"),
                layout_rows(cx)?,
            ]);
            ObligationCache::open(cache.key, &namespace, cache.file)?
        }
        None => ObligationCache::disabled(),
    };
    let mut keys = Keys {
        identities: Identities::cache(),
    };
    // Distinct assumptions stay in the authenticated obligation key, so an
    // edit and its undo keep their own results in the same receipt.
    let admitted_key = if cache.active() {
        let assumptions = if input.assumptions.is_empty() {
            Json::Null
        } else {
            Json::from(input_sha256.as_str())
        };
        Json::Array(vec![keys.hex(cx, &admitted)?, assumptions])
    } else {
        Json::Null
    };

    let mut actions = Vec::new();
    for (ordinal, (action, root)) in action_roots(cx)?.into_iter().enumerate() {
        let mut row = ActionRow {
            alternatives: 0,
            occurrences: BigUint::default(),
            outside_constraint: BigUint::default(),
        };
        let call = Call {
            expr: root,
            env: &env,
            init: false,
            guard: cx.manager.constant(true),
            assigned: &unassigned,
            action_conjunct: false,
        };
        // Only admitted states take actions.
        ops::narrowed(cx, &admitted, |cx| {
            dialect::branches(cx, &call, &mut |cx, guard, writes| {
                let source = cx.manager.and(&admitted, &guard)?;
                if cx.manager.is_false(&source) {
                    return Ok(());
                }
                let bits = dialect::encode(cx, writes, Some(&guard))?;
                let mut updated = Vec::new();
                for (bit, value) in bits.iter() {
                    if *value != cx.manager.current(*bit)? {
                        updated.push((*bit, value.clone()));
                    }
                }
                let destination_in = cx.manager.compose(&constraint, &updated)?;
                let kept = cx.manager.and(&source, &destination_in)?;
                let (source_key, keep_key) = if cache.active() {
                    let source_key = Json::Array(vec![admitted_key.clone(), keys.hex(cx, &guard)?]);
                    let keep_key = Json::Array(vec![
                        source_key.clone(),
                        keys.term(cx, &constraint, &updated)?,
                    ]);
                    (source_key, keep_key)
                } else {
                    (Json::Null, Json::Null)
                };
                preserve(
                    cx,
                    &mut cache,
                    &mut keys,
                    &source,
                    &source_key,
                    &updated,
                    &target,
                    &format!("{action} destination safety"),
                    capture.as_deref_mut(),
                    Obligation::DestinationSafety,
                    (&action, ordinal),
                )?;
                for (index, term) in clauses.iter().enumerate() {
                    preserve(
                        cx,
                        &mut cache,
                        &mut keys,
                        &kept,
                        &keep_key,
                        &updated,
                        term,
                        &format!("{action} preservation clause {}", index + 1),
                        capture.as_deref_mut(),
                        Obligation::Consecution,
                        (&action, ordinal),
                    )?;
                }
                row.alternatives += 1;
                row.occurrences += count::state_count(cx, &source)?;
                let leaving = cx.manager.not(&destination_in)?;
                let left = cx.manager.and(&source, &leaving)?;
                row.outside_constraint += count::state_count(cx, &left)?;
                Ok(())
            })
        })?;
        actions.push(Json::object([
            ("action", Json::from(action)),
            ("alternatives", Json::from(row.alternatives)),
            ("occurrences", Json::from(row.occurrences)),
            ("outside_constraint", Json::from(row.outside_constraint)),
        ]));
    }

    let mut certificate = Row::new();
    certificate
        .insert("format", formats::NAMED_INDUCTION)
        .insert("property", question.property)
        .insert("candidate", question.candidate)
        .insert("layout", question.layout)
        .insert("input_sha256", input_sha256)
        .insert("clauses", clauses.len())
        .insert("state_bits", u64::from(cx.model.width))
        .insert("candidate_bdd_nodes", cx.manager.dag_size(&predicate)?)
        .insert("admitted_valuations", count::state_count(cx, &admitted)?)
        .insert("initial_valuations", count::state_count(cx, &initial)?)
        .insert("actions", Json::Array(actions));
    Ok(Proof {
        certificate,
        cache: cache.finish()?,
    })
}

#[cfg(test)]
mod tests {
    use super::{python_str, sha256};
    use crate::pyjson::Json;

    #[test]
    fn a_valuation_reads_as_python_prints_a_dict() {
        let state = Json::object([
            ("x", Json::from(1_u64)),
            ("on", Json::Bool(true)),
            ("pc", Json::from("it's")),
            (
                "f",
                Json::object([(
                    "fcn",
                    Json::Array(vec![Json::Array(vec![
                        Json::object([("model", Json::from("p1"))]),
                        Json::Null,
                    ])]),
                )]),
            ),
        ]);
        let mut text = String::new();
        python_str(&state, &mut text);
        assert_eq!(
            text,
            r#"{'x': 1, 'on': True, 'pc': "it's", 'f': {'fcn': [[{'model': 'p1'}, None]]}}"#
        );
    }

    #[test]
    fn the_digest_is_lower_case_hex() {
        assert_eq!(
            sha256(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }
}
