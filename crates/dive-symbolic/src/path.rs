//! Symbolic paths.
//!
//! Exact-depth layers of one relation answer several path bounds, and a
//! k-induction step can close the question for every depth. The `path`
//! dialect records action escapes on their exact source guards, so only an
//! admitted source state that takes such an action refuses the query.
//!
//! A layer here is every state at exactly that depth, revisits and
//! stuttering included, not the states first reached there: a path bound
//! asks whether some execution of exactly that length exists.
//!
//! The query is bound in a receipt ([`formats::PATH_RECEIPT`]): the
//! canonical digest of the document ([`input_digest`]), the digests of the
//! module and configuration, the layout invariant, the bounds and the
//! induction length. A receipt is never trusted. Verifying one is a full
//! check whose result must equal the stored one ([`bound_by`],
//! [`same_receipt`]). A receipt of the Python preview
//! ([`formats::PATH_RECEIPT_V1`]) bound the exporter's bytes and binary,
//! which no Rust build reproduces; it is read with the parts of its binding
//! a reader can recompute and the same full check.
//!
//! Ported from `scripts/symbolic/bounded_path.py` (`PathModel`, `image`,
//! `induction_step`, `solve`, and the pure part of `check`).

mod enumerate;
mod simulation;
mod temporal;

use std::any::Any;
use std::cell::{OnceCell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use num_bigint::{BigInt, BigUint};
use num_traits::{FromPrimitive as _, Zero as _};

use dive_ir::{ExprId, Ir};

use crate::allocate::{Plan, TableOrder};
use crate::bdd::{Bdd, Manager};
use crate::bind::{self, SEARCH_BIT_LIMIT};
use crate::count;
use crate::dialect::{self, Dialect};
use crate::error::{Error, LayoutExit, require};
use crate::formats;
use crate::inferred::Unanswered;
use crate::input::SymbolicInput;
use crate::layout;
use crate::limits::{ALTERNATIVES, Limits};
use crate::model::{Bound, Counts, Cx, Path, Types};
use crate::ordered::OrderedMap;
use crate::partition;
use crate::predicate;
use crate::property::infer;
use crate::pyjson::{self, Json, Style};
use crate::pyrepr::Key;
use crate::report::{Count, Ending, Row};
use crate::schedule;
use crate::seal;
use crate::search;
use crate::session::DEFAULT_TYPE_INVARIANT;
use crate::step_box;
use crate::symmetry::permuted::{Permuted, Renamings};
use crate::witness::Trace;

/// The `strategy` of a symbolic-path row.
pub const STRATEGY: &str = "symbolic-path";

/// Symmetry requires a configured layout on which to prove the group action.
pub const SYMMETRY: &str = "symbolic paths with SYMMETRY require a configured finite layout";
/// Refusal: an admitted state of a layer takes an action whose assignment
/// leaves the layout.
pub const OUTSIDE_LAYOUT: &str = LayoutExit::PathSource.reason();
/// Refusal: the receipt to verify binds another query.
pub const BINDING_MISMATCH: &str = "path receipt does not match the bound query";
/// Refusal: the receipt to verify states another result than the fresh
/// check, or the fresh check found a counterexample.
pub const RECEIPT_DIFFERS: &str = "path receipt differs from freshly checked obligations";
/// Refusal: the path bounds are empty. `max()` of an empty set in Python;
/// `dive-api` refuses the request before it gets here.
pub const NO_BOUNDS: &str = "max() arg is an empty sequence";
/// Refusal: the receipt file is larger than [`predicate::MAX_BYTES`].
pub const RECEIPT_FILE_LIMIT: &str = "path receipt exceeds the file limit";

/// The prefix of a receipt file that is not JSON.
const UNREADABLE: &str = "unreadable path receipt: ";

/// The members of a Python preview receipt's binding.
const V1_BINDING: &[&str] = &[
    "format",
    "input_sha256",
    "exporter_sha256",
    "source_sha256",
    "type_invariant",
    "bounds",
    "k_induction",
];

/// The members of the binding both versions share and a reader recomputes.
const SHARED_BINDING: &[&str] = &["source_sha256", "type_invariant", "bounds", "k_induction"];

/// One symbolic-path query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Query<'a> {
    /// The configured invariant that declares the layout, or `None` for the
    /// first configured invariant that binds as one, else a layout inferred
    /// from `Init` and grown by the assignments that leave it ([`check`]).
    pub type_invariant: Option<&'a str>,
    /// The path bounds to answer.
    pub bounds: &'a [u32],
    /// The length of the k-induction step, when one is asked for.
    pub k_induction: Option<u32>,
}

impl Query<'_> {
    /// The requested depths and the last layer needed for the induction step too.
    fn layer_bounds(&self) -> Result<(Vec<u32>, u32), Error> {
        let bounds = self.sorted_bounds();
        let last = bounds
            .last()
            .copied()
            .ok_or_else(|| Error::refusal(NO_BOUNDS))?
            .max(self.k_induction.unwrap_or(0));
        Ok((bounds, last))
    }

    /// The bounds in increasing order, each once: `sorted(set(bounds))`.
    #[must_use]
    pub fn sorted_bounds(&self) -> Vec<u32> {
        let mut bounds = self.bounds.to_vec();
        bounds.sort_unstable();
        bounds.dedup();
        bounds
    }

    /// The induction length when a step is asked for: Python's `if
    /// induction`, so a length of 0 asks for none.
    fn induction(&self) -> Option<u32> {
        self.k_induction.filter(|length| *length > 0)
    }
}

/// The dialect of `PathModel`: an action that leaves the layout is recorded
/// on its exact source guard instead of refusing the model. Reading `Init`
/// still refuses.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PathDialect;

impl Dialect for PathDialect {
    fn kind(&self) -> &'static str {
        "path"
    }

    fn initial_predicate(&self) -> bool {
        true
    }

    fn defers_partials(&self) -> bool {
        true
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn layout_escape(
        &self,
        cx: &mut Cx<'_>,
        path: &Path,
        outside: &OrderedMap<Key, Bdd>,
        guard: Option<&Bdd>,
        reason: &'static str,
    ) -> Result<bool, Error> {
        let _ = (path, reason);
        let Some(guard) = guard else {
            return Ok(false);
        };
        let invalid = cx.manager.any(outside.values())?;
        cx.model.record_outside(cx.manager, guard, &invalid)?;
        Ok(true)
    }
}

/// The path dialect over an inferred layout: the layout read from `Init`
/// on the first trial, from its membership conjuncts or its values, and grown by the recorded escapes afterwards
/// ([`infer`]). An action that leaves it is recorded on its exact source
/// guard, as [`PathDialect`] records it, together with the alternatives it
/// leaves for.
#[derive(Debug, Default)]
pub struct InferredPathDialect {
    /// The layout of this trial; `None` reads it from `Init`.
    inferred: Option<Rc<Types>>,
    /// Only searches expanding exact reached layers may filter growth.
    growth: Option<RefCell<crate::inferred::Growth>>,
    /// Functions that a step assigns a tuple. Shared across bind attempts
    /// so only the variable that failed changes representation on retry.
    sequences: Rc<RefCell<BTreeSet<String>>>,
    /// The functions whose assignments require another form, in the order in
    /// which the trials asked for it.
    reshaped: Rc<RefCell<Vec<(infer::Place, infer::Form)>>>,
    /// The alternatives enabled assignments leave the layout for.
    escapes: RefCell<infer::Escapes>,
    /// The encoded states, once an escape needs them.
    domain: RefCell<Option<Bdd>>,
    /// Where the last refusal came from.
    refused: Rc<RefCell<Option<Refused>>>,
    /// Under a configured symmetry, the permutations of this trial's layout
    /// once they are proved.
    permuted: Option<OnceCell<Permuted>>,
}

/// The innermost expression that raised a refusal, outside the modules dive
/// ships when one of the specification's own led there.
#[derive(Debug)]
pub(crate) struct Refused {
    reason: String,
    expr: ExprId,
}

impl Refused {
    /// Whether the expression is in a module dive ships, standard or
    /// bundled, and not in one of the specification's.
    fn in_library(&self, ir: &Ir) -> bool {
        ir.nodes()
            .get(self.expr.index())
            .and_then(|node| node.origin.file)
            .and_then(|file| ir.files().get(file.index()))
            .is_none_or(|file| file.standard || file.display.starts_with("<bundled:"))
    }

    /// The source location of the expression that raised `error`, when this
    /// is the refusal it recorded.
    pub(crate) fn location(&self, ir: &Ir, error: &Error) -> Option<String> {
        if self.reason != error.refusal_reason()? {
            return None;
        }
        let node = ir.nodes().get(self.expr.index())?;
        Some(ir.location(&node.origin))
    }
}

impl InferredPathDialect {
    /// The dialect of the trial over `inferred`; `None` reads `Init`.
    fn over(
        inferred: Option<Rc<Types>>,
        reached_only: bool,
        sequences: Rc<RefCell<BTreeSet<String>>>,
        reshaped: Rc<RefCell<Vec<(infer::Place, infer::Form)>>>,
        refused: Rc<RefCell<Option<Refused>>>,
        symmetric: bool,
    ) -> Self {
        Self {
            refused,
            permuted: symmetric.then(OnceCell::new),
            inferred,
            sequences,
            growth: reached_only.then(RefCell::default),
            reshaped,
            ..Self::default()
        }
    }

    /// Whether [`Self::tuple_assignment`] can get the function at `path`
    /// another representation.
    pub(crate) fn can_retry(cx: &Cx<'_>, path: &Path) -> bool {
        !path.is_empty() && cx.dialect.as_any().is::<Self>()
    }

    /// A top-level function failed to hold a tuple assignment. Only
    /// inference from Init can try another representation of the source.
    pub(crate) fn tuple_assignment(cx: &Cx<'_>, path: &Path) {
        if let [Key::Model(name)] = path.as_slice()
            && let Some(dialect) = cx.dialect.as_any().downcast_ref::<Self>()
        {
            if dialect.inferred.is_none() {
                dialect.sequences.borrow_mut().insert(name.clone());
            } else {
                // An earlier trial can first expose this assignment by
                // growing a different field. Preserve all the bounds it
                // has learned while making this map's keys optional.
                Self::sparse_assignment(cx, path);
            }
        } else {
            Self::reshape(cx, path, infer::Form::Sequence);
        }
    }

    /// Retry an inferred function with one optional slot per key.
    pub(crate) fn sparse_assignment(cx: &Cx<'_>, path: &Path) {
        Self::reshape(cx, path, infer::Form::Optional);
    }

    fn reshape(cx: &Cx<'_>, path: &Path, form: infer::Form) {
        if let Some(dialect) = cx.dialect.as_any().downcast_ref::<Self>()
            && let Some(place) = infer::place(cx, path)
        {
            let mut places = dialect.reshaped.borrow_mut();
            let entry = (place, form);
            if !places.contains(&entry) {
                places.push(entry);
            }
        }
    }

    /// The proved permutations, under a configured symmetry.
    pub(crate) fn permuted(&self) -> Option<&Permuted> {
        self.permuted.as_ref()?.get()
    }

    /// Whether the document configures a symmetry.
    pub(crate) fn permutes(&self) -> bool {
        self.permuted.is_some()
    }

    /// Keeps the permutations proved for this trial's layout.
    pub(crate) fn proved(&self, permutations: Permuted) -> Result<(), Error> {
        self.permuted
            .as_ref()
            .and_then(|slot| slot.set(permutations).ok())
            .ok_or_else(|| Error::Bug("permutations proved twice for one layout".to_owned()))
    }

    /// The alternatives the bound relation leaves the layout for.
    pub(crate) fn escapes(&self) -> infer::Escapes {
        self.escapes.borrow().clone()
    }
}

impl Dialect for InferredPathDialect {
    fn left_by(&self, cx: &Cx<'_>, expr: ExprId, refusal: &Error, within: bool) {
        let Some(reason) = refusal.refusal_reason() else {
            return;
        };
        let mut refused = self.refused.borrow_mut();
        if let Some(inner) = refused.as_mut()
            && within
            && inner.reason == reason
        {
            // The same refusal, further out. One that the engine recovered
            // from before it read `expr` is not `within` it.
            if inner.in_library(cx.ir) {
                inner.expr = expr;
            }
            return;
        }
        *refused = Some(Refused { reason, expr });
    }

    fn kind(&self) -> &'static str {
        "path"
    }

    fn counts(
        &self,
        cx: &mut Cx<'_>,
        states: &Bdd,
        symmetry: bool,
        initial_generated: &BigUint,
    ) -> Result<Option<Counts>, Error> {
        match self.permuted() {
            Some(permuted) => permuted.counts(cx, states, symmetry, initial_generated),
            None if symmetry => Err(Error::Bug("orbit counts without a proof".to_owned())),
            None => Ok(None),
        }
    }

    fn initial_predicate(&self) -> bool {
        true
    }

    fn structural_sequences(&self) -> bool {
        true
    }

    fn defers_partials(&self) -> bool {
        true
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn layout_types(&self, cx: &mut Cx<'_>, name: Option<&str>) -> Result<Option<Types>, Error> {
        let _ = name;
        let source = if let Some(inferred) = &self.inferred {
            cx.model.grown_layout = true;
            (**inferred).clone()
        } else {
            // An `Init` that is a conjunction of `x \in S` and `x \subseteq S`
            // bounds every initial state as a type invariant does. Otherwise
            // the layout is read from the values `Init` assigns.
            let init = cx.model.doc.init;
            match layout::infer_types(cx, init) {
                Err(Error::Refusal(_)) => {
                    let sequences = self.sequences.borrow().clone();
                    infer::initial_layout_with_sequences(cx, &sequences)?
                }
                read => read?,
            }
        };
        let mut layout = Types::new();
        for (var, bound) in source {
            let mut bound = bound;
            for (place, form) in self.reshaped.borrow().iter() {
                if place.var == var {
                    bound = infer::reshaped(cx, &bound, &place.steps, *form)?;
                }
            }
            layout.insert(var, bound);
        }
        Ok(Some(layout))
    }

    fn layout_escape(
        &self,
        cx: &mut Cx<'_>,
        path: &Path,
        outside: &OrderedMap<Key, Bdd>,
        guard: Option<&Bdd>,
        reason: &'static str,
    ) -> Result<bool, Error> {
        let _ = reason;
        if cx.model.comparing
            && let Some(guard) = guard
        {
            let invalid = cx.manager.any(outside.values())?;
            cx.model.record_outside(cx.manager, guard, &invalid)?;
            return Ok(true);
        }
        let Some(guard) = guard else {
            return Ok(false);
        };
        if let Some(growth) = &self.growth {
            growth.borrow_mut().record(cx, path, outside, guard)?;
            return Ok(true);
        }
        for states in infer::escape(cx, &self.domain, &self.escapes, path, outside, guard)? {
            cx.model.record_outside(cx.manager, guard, &states)?;
        }
        Ok(true)
    }
}

/// The row's `layout` prefix for a layout a configured invariant declares.
pub const INVARIANT_LAYOUT: &str = "invariant:";

/// The row's `layout` for a layout inferred from `Init` and grown by the
/// assignments that leave it.
pub const INFERRED_LAYOUT: &str = "inferred";

/// What a symbolic-path check found, before `dive-api` validates a trace,
/// verifies or writes a receipt and finishes the row.
#[derive(Clone, Debug, PartialEq)]
pub struct Answer {
    /// The row `solve` returns: the `result` a receipt stores.
    pub result: Row,
    /// The counterexample candidate of a violated bound.
    pub trace: Option<Trace>,
    /// Further paths from [`enumerate`]. Every path, including the
    /// first one in `trace`, still requires independent validation.
    pub additional: Vec<Trace>,
    /// A behavior requested by [`check_with_example`], only on a run
    /// without a violation and with an admitted initial state.
    pub example: Option<Json>,
    /// The state bits of the layout.
    pub state_bits: u32,
    /// The merged actions of the relation.
    pub relation_actions: usize,
    /// The configured invariants, in check order.
    pub active_properties: Vec<String>,
    /// Seconds to bind the model and build its relation.
    pub relation_build_seconds: f64,
    /// Seconds of each completed depth, rounded to nanoseconds.
    pub depth_seconds: Vec<f64>,
    /// Seconds of the layers and the induction step.
    pub query_seconds: f64,
    /// Where the layout came from: [`INVARIANT_LAYOUT`] and the name of the
    /// configured invariant that declared it, or [`INFERRED_LAYOUT`].
    pub layout: String,
}

impl Answer {
    /// The answer over the layout `layout` describes.
    fn laid_out(self, layout: String) -> Self {
        Self { layout, ..self }
    }

    /// The fields every row of the strategy ends with: `strategy`, the
    /// `query` it answered (`binding`), the size of the relation, the
    /// invariants checked and the timings.
    #[must_use]
    pub fn tail(&self, binding: &Json) -> Row {
        let names: Vec<Json> = self
            .active_properties
            .iter()
            .map(|name| Json::from(name.as_str()))
            .collect();
        let depths: Vec<Json> = self.depth_seconds.iter().map(|&s| Json::Float(s)).collect();
        let mut row = Row::new();
        row.insert("strategy", STRATEGY)
            .insert("query", binding.clone())
            .insert("layout", self.layout.as_str())
            .insert("state_bits", u64::from(self.state_bits))
            .insert("relation_actions", self.relation_actions)
            .insert("active_properties", Json::Array(names))
            .insert(
                "relation_build_seconds",
                Json::Float(self.relation_build_seconds),
            )
            .insert("depth_seconds", Json::Array(depths))
            .insert("query_seconds", Json::Float(self.query_seconds));
        row
    }
}

/// The layout invariant of a path query: the requested one, otherwise the
/// configured invariant named [`DEFAULT_TYPE_INVARIANT`], otherwise none,
/// and [`check`] chooses it.
///
/// [`DEFAULT_TYPE_INVARIANT`]: crate::session::DEFAULT_TYPE_INVARIANT
#[must_use]
pub fn layout_invariant<'a>(input: &SymbolicInput, requested: Option<&'a str>) -> Option<&'a str> {
    let default = crate::session::DEFAULT_TYPE_INVARIANT;
    requested.or_else(|| {
        input
            .invariants
            .iter()
            .any(|invariant| invariant.name == default)
            .then_some(default)
    })
}

/// The refusals `check` makes before it binds the document. A
/// configuration with no invariant is checked for deadlock and evaluation
/// errors, like one that names `CHECK_DEADLOCK TRUE`.
///
/// # Errors
///
/// [`SYMMETRY`], an invalid group, or a property or action constraint
/// whose preservation under the group is not checked.
pub fn admit(input: &SymbolicInput) -> Result<(), Error> {
    if let Some(declaration) = &input.symmetry {
        require(!input.invariants.is_empty(), SYMMETRY)?;
        require(
            input.action_constraints.is_empty(),
            "symbolic paths with SYMMETRY and ACTION_CONSTRAINT",
        )?;
        require(
            input.init_properties.is_empty()
                && input.step_properties.as_ref().is_none_or(Vec::is_empty)
                && input.temporal.is_empty(),
            "symbolic paths with SYMMETRY and initial, step or temporal properties",
        )?;
        crate::symmetry::group::finite_group(declaration)?;
    }
    Ok(())
}

/// The canonical digest of a document: the SHA-256 of its JSON form packed
/// with sorted keys, compact separators and ASCII escapes
/// ([`seal::digest`]). In Python,
/// `sha256(json.dumps(doc, sort_keys=True, separators=(",", ":")))` of the
/// exporter's document gives the same digest. The document names its
/// files as they were given, so the digest changes when they move.
///
/// # Errors
///
/// [`Error::Bug`] when the document has no JSON form.
pub fn input_digest(input: &SymbolicInput) -> Result<String, Error> {
    let value = serde_json::to_value(input)
        .map_err(|error| Error::Bug(format!("a document without a JSON form: {error}")))?;
    seal::digest(&crate::pyjson::from_serde(&value))
}

/// The binding of `query` on `input`: what a receipt of it is bound to and
/// what the row reports as `query`. `sources` are the SHA-256 digests of
/// the module and the configuration as the checker read them.
///
/// # Errors
///
/// [`input_digest`]'s error.
pub fn binding(
    input: &SymbolicInput,
    query: &Query<'_>,
    sources: &[String],
) -> Result<Json, Error> {
    let bounds: Vec<Json> = query
        .sorted_bounds()
        .into_iter()
        .map(|bound| Json::from(u64::from(bound)))
        .collect();
    Ok(Json::object([
        ("format", Json::from(formats::PATH_RECEIPT)),
        ("input_sha256", Json::from(input_digest(input)?)),
        (
            "source_sha256",
            Json::Array(sources.iter().map(|s| Json::from(s.as_str())).collect()),
        ),
        ("type_invariant", Json::from(query.type_invariant)),
        ("bounds", Json::Array(bounds)),
        ("k_induction", Json::from(query.k_induction.map(u64::from))),
    ]))
}

/// The receipt of a check: its binding and the result it found.
#[must_use]
pub fn receipt(binding: &Json, result: &Row) -> Json {
    Json::object([("binding", binding.clone()), ("result", result.to_json())])
}

/// The bytes of a receipt file: `json.dumps(receipt, sort_keys=True)` and a
/// newline.
///
/// # Errors
///
/// None for a receipt [`receipt`] built.
pub fn receipt_bytes(receipt: &Json) -> Result<Vec<u8>, Error> {
    let mut text = pyjson::dumps_with(receipt, Style::SORTED)?;
    text.push('\n');
    Ok(text.into_bytes())
}

/// The JSON document of a receipt file, read as `json.loads` reads it, with
/// integers exact.
///
/// # Errors
///
/// [`RECEIPT_FILE_LIMIT`] for more than [`predicate::MAX_BYTES`], and a
/// refusal that starts `unreadable path receipt: ` for bytes that are not
/// JSON.
pub fn read_receipt(bytes: &[u8]) -> Result<Json, Error> {
    if bytes.len() > predicate::MAX_BYTES {
        return Err(Error::refusal(RECEIPT_FILE_LIMIT));
    }
    predicate::read(bytes).map_err(|error| match error {
        Error::Refusal(reason) => match reason.strip_prefix("unreadable predicate file: ") {
            Some(rest) => Error::refusal(format!("{UNREADABLE}{rest}")),
            None => Error::Refusal(reason),
        },
        other => other,
    })
}

/// Whether the receipt `expect` binds the query whose binding is `binding`:
/// Python's `isinstance(expect, dict) and expect.get("binding") == binding`.
/// A preview receipt binds when its binding has exactly the preview's
/// members and the ones a reader can recompute are equal; its exporter
/// digests cannot be recomputed, and the full check that follows stands in
/// for them.
#[must_use]
pub fn bound_by(expect: &Json, binding: &Json) -> bool {
    let Some(stored) = expect.get("binding") else {
        return false;
    };
    if python_equal(stored, binding) {
        return true;
    }
    let Json::Object(members) = stored else {
        return false;
    };
    stored.get("format").and_then(Json::as_str) == Some(formats::PATH_RECEIPT_V1)
        && members.len() == V1_BINDING.len()
        && V1_BINDING
            .iter()
            .all(|key| members.contains_key(&(*key).to_owned()))
        && SHARED_BINDING
            .iter()
            .all(|key| match (stored.get(key), binding.get(key)) {
                (Some(left), Some(right)) => python_equal(left, right),
                _ => false,
            })
}

/// Whether the receipt `expect`, already [`bound_by`] `binding`, states
/// `result`: Python's `receipt == expect`. A preview receipt's binding is
/// not compared again.
#[must_use]
pub fn same_receipt(expect: &Json, binding: &Json, result: &Row) -> bool {
    let fresh = receipt(binding, result);
    if python_equal(expect, &fresh) {
        return true;
    }
    let (Json::Object(members), Some(stored)) = (expect, expect.get("result")) else {
        return false;
    };
    members.len() == 2
        && members.contains_key(&"binding".to_owned())
        && expect
            .get("binding")
            .and_then(|binding| binding.get("format"))
            .and_then(Json::as_str)
            == Some(formats::PATH_RECEIPT_V1)
        && python_equal(stored, &result.to_json())
}

/// A number as Python compares it: `bool` is an `int`, and an `int` equals
/// a `float` of the same value.
enum Number<'a> {
    Int(std::borrow::Cow<'a, BigInt>),
    Float(f64),
}

fn number(value: &Json) -> Option<Number<'_>> {
    match value {
        Json::Bool(flag) => Some(Number::Int(std::borrow::Cow::Owned(BigInt::from(
            u8::from(*flag),
        )))),
        Json::Int(int) => Some(Number::Int(std::borrow::Cow::Borrowed(int))),
        Json::Float(float) => Some(Number::Float(*float)),
        _ => None,
    }
}

/// Python's `==` on two values `json.loads` returns.
#[allow(
    clippy::float_cmp,
    reason = "Python compares floats exactly; NaN equals nothing"
)]
fn python_equal(left: &Json, right: &Json) -> bool {
    if let (Some(a), Some(b)) = (number(left), number(right)) {
        return match (a, b) {
            (Number::Int(a), Number::Int(b)) => a == b,
            (Number::Float(a), Number::Float(b)) => a == b,
            (Number::Int(int), Number::Float(float)) | (Number::Float(float), Number::Int(int)) => {
                float.is_finite()
                    && float.fract().is_zero()
                    && BigInt::from_f64(float).is_some_and(|whole| whole == *int)
            }
        };
    }
    match (left, right) {
        (Json::Null, Json::Null) => true,
        (Json::Str(a), Json::Str(b)) => a == b,
        (Json::Array(a), Json::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| python_equal(x, y))
        }
        (Json::Object(a), Json::Object(b)) => {
            a.len() == b.len()
                && a.iter()
                    .all(|(key, x)| b.get(key).is_some_and(|y| python_equal(x, y)))
        }
        _ => false,
    }
}

/// On an escape, record just the values needed to retry this layer.
/// Other layouts and induction keep the full relation's alternatives.
pub(crate) fn leaves_layout(cx: &mut Cx<'_>, admitted: &Bdd) -> Result<bool, Error> {
    let leaving = cx.model.leaves_layout(cx.manager, admitted)?;
    if leaving
        && let Some(dialect) = cx.dialect.as_any().downcast_ref::<InferredPathDialect>()
        && let Some(growth) = &dialect.growth
    {
        *dialect.escapes.borrow_mut() = growth.borrow().at(cx.manager, admitted)?;
    }
    Ok(leaving)
}

/// Whether [`leaves_layout`] keeps only the values a layer needs.
pub(crate) fn grows_by_reached(cx: &Cx<'_>) -> bool {
    cx.dialect
        .as_any()
        .downcast_ref::<InferredPathDialect>()
        .is_some_and(|dialect| dialect.growth.is_some())
}

/// The admitted states of `layer` and their successors under every action:
/// `bounded_path`'s `image`.
fn image(cx: &mut Cx<'_>, layer: &Bdd, stage: Stage) -> Result<Bdd, TrialError> {
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(layer, &constraint)?;
    if matches!(stage, Stage::Induction) {
        cx.model
            .check_action_partials(cx.manager, &admitted)
            .map_err(TrialError::induction_partial)?;
    }
    if leaves_layout(cx, &admitted)? {
        return Err(Error::LeavesLayout(LayoutExit::PathSource).into());
    }
    let next = schedule::path_image(cx, &admitted)?;
    Ok(next)
}

/// What an image is taken for.
#[derive(Clone, Copy)]
enum Stage {
    Layer,
    Induction,
}

enum TrialError {
    InductionPartial(Error),
    Other(Error),
}

impl TrialError {
    fn induction_partial(error: Error) -> Self {
        match error {
            Error::Refusal(_) => Self::InductionPartial(error),
            _ => Self::Other(error),
        }
    }
}

impl From<Error> for TrialError {
    fn from(error: Error) -> Self {
        Self::Other(error)
    }
}

impl From<TrialError> for Error {
    fn from(error: TrialError) -> Self {
        match error {
            TrialError::InductionPartial(error) | TrialError::Other(error) => error,
        }
    }
}

/// The successors of the admitted states of `layer` that an
/// `ACTION_CONSTRAINT` rejects. TLC checks their invariants and does not go
/// on from them.
fn rejected(cx: &mut Cx<'_>, layer: &Bdd) -> Result<Option<Bdd>, Error> {
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(layer, &constraint)?;
    search::rejected_successors(cx, &admitted)
}

/// The states of a depth whose invariants are read: its layer and the
/// successors an `ACTION_CONSTRAINT` rejects on the way to it.
fn with_rejected(cx: &mut Cx<'_>, layer: &Bdd, beyond: Option<&Bdd>) -> Result<Bdd, Error> {
    match beyond {
        Some(beyond) => Ok(cx.manager.or(layer, beyond)?),
        None => Ok(layer.clone()),
    }
}

/// The property broken at the depth of the last of `layers`: by an initial
/// state at the first depth, otherwise by a step into the layer.
fn broken_property(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    layer: &Bdd,
) -> Result<Option<(Ending, Bdd)>, Error> {
    let Some(previous) = layers.len().checked_sub(2).and_then(|i| layers.get(i)) else {
        return search::broken_initially(cx, layer);
    };
    let constraint = cx.model.constraint.clone();
    let sources = cx.manager.and(previous, &constraint)?;
    step_box::violation(cx, &sources)
}

/// The row and path of the first invariant that fails in `seen`, the states
/// read at the depth of the last of `layers`.
fn violated(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    seen: &Bdd,
    properties: &[(String, Bdd)],
) -> Result<Option<(Row, Option<Trace>)>, Error> {
    for (name, safe) in properties {
        let unsafe_states = cx.manager.not(safe)?;
        let bad = cx.manager.and(seen, &unsafe_states)?;
        if !cx.manager.is_false(&bad) {
            let ending = Ending::Invariant { name: name.clone() };
            let mut path = layers.to_vec();
            if let Some(last) = path.last_mut() {
                *last = seen.clone();
            }
            return search::failure(cx, &path, &bad, &ending, false).map(Some);
        }
    }
    Ok(None)
}

/// The k-induction step of `length`: from every legal state that satisfies
/// the invariants, `length` constrained steps through safe states, then
/// one unsafe state, or none. The last step may be one an
/// `ACTION_CONSTRAINT` rejects. The base case is the layers up to `length`.
/// With deadlock checked, a safe state is also not `deadlocked`.
fn induction_step(
    cx: &mut Cx<'_>,
    length: u32,
    deadlocked: Option<&Bdd>,
) -> Result<Json, TrialError> {
    let mut predicates: Vec<Bdd> = cx
        .model
        .properties
        .iter()
        .map(|(_, term)| term.clone())
        .collect();
    if let Some(deadlocked) = deadlocked {
        predicates.push(cx.manager.not(deadlocked)?);
    }
    let safe = cx.manager.conjunction(&predicates)?;
    // No field takes one of its padding codes.
    let mut terms = Vec::new();
    let leaves: Vec<_> = cx.model.layout.values().cloned().collect();
    for leaf in leaves {
        let Some(choices) = leaf.choices.as_ref().filter(|choices| !choices.is_empty()) else {
            continue;
        };
        let bits = leaf
            .bits
            .iter()
            .map(|&bit| cx.manager.current(bit))
            .collect::<Result<Vec<_>, _>>()?;
        for (index, key) in choices.iter().enumerate() {
            if key.is_padding() {
                let code = u64::try_from(index)
                    .map_err(|_| Error::Bug("a padding code past 64 bits".to_owned()))?;
                let padded = cx.manager.encoding(&bits, code)?;
                terms.push(cx.manager.not(&padded)?);
            }
        }
    }
    terms.push(crate::eval::structural::canonical(cx)?);
    let legal = cx.manager.conjunction(&terms)?;
    // The invariants are read in every legal state, reached or not, and
    // in every state the chain reaches.
    cx.model
        .check_invariant_partials(cx.manager, &legal)
        .map_err(TrialError::induction_partial)?;
    let mut frontier = cx.manager.and(&legal, &safe)?;
    // What the last step of a chain can reach besides its image: successors
    // an `ACTION_CONSTRAINT` rejects, and those of a step that breaks an
    // action property.
    let mut last_rejected = None;
    let mut broken = None;
    for depth in 1..=length {
        cx.limits.check()?;
        let source = frontier;
        if depth == length {
            last_rejected = rejected(cx, &source)?;
            let constraint = cx.model.constraint.clone();
            let admitted = cx.manager.and(&source, &constraint)?;
            broken = step_box::violation(cx, &admitted)?.map(|(_, target)| target);
        }
        frontier = image(cx, &source, Stage::Induction)?;
        cx.model
            .check_invariant_partials(cx.manager, &frontier)
            .map_err(TrialError::induction_partial)?;
        if depth < length {
            frontier = cx.manager.and(&frontier, &safe)?;
        }
    }
    let unsafe_states = cx.manager.not(&safe)?;
    let mut bad = cx.manager.and(&frontier, &unsafe_states)?;
    if let Some(broken) = broken {
        bad = cx.manager.or(&bad, &broken)?;
    }
    // A rejected successor is never expanded, so it can be no deadlock.
    if let Some(beyond) = last_rejected {
        cx.model
            .check_invariant_partials(cx.manager, &beyond)
            .map_err(TrialError::induction_partial)?;
        let properties: Vec<Bdd> = cx
            .model
            .properties
            .iter()
            .map(|(_, term)| term.clone())
            .collect();
        let holds = cx.manager.conjunction(&properties)?;
        let fails = cx.manager.not(&holds)?;
        let beyond = cx.manager.and(&beyond, &fails)?;
        bad = cx.manager.or(&bad, &beyond)?;
    }
    let mut result = OrderedMap::new();
    result.insert("bound".to_owned(), Json::from(u64::from(length)));
    result.insert("base".to_owned(), Json::from("unsat"));
    result.insert("step".to_owned(), Json::from("unsat"));
    if !cx.manager.is_false(&bad) {
        result.insert("step".to_owned(), Json::from("sat"));
        let bits: Vec<_> = cx.model.variables().collect();
        let point = cx
            .manager
            .pick(&bad, &bits)?
            .ok_or_else(|| Error::Bug("a nonempty set without a state".to_owned()))?;
        let values = dialect::decode(cx, &point)?;
        result.insert("final_assignment".to_owned(), Json::Object(values));
    }
    Ok(Json::Object(result))
}

/// The admitted states no action can leave, when deadlock is checked (by
/// default, or unless the configuration says `CHECK_DEADLOCK FALSE`): the
/// deadlock of [`search::violations`].
fn deadlocked(cx: &mut Cx<'_>) -> Result<Option<Bdd>, Error> {
    if !cx.model.doc.check_deadlock {
        return Ok(None);
    }
    // A state whose every step an `ACTION_CONSTRAINT` rejects has
    // successors.
    let mut guards = search::actions(cx)?;
    guards.extend(partition::excluded(cx)?);
    let enabled = cx.manager.any(guards.iter().map(|(guard, _)| guard))?;
    let disabled = cx.manager.not(&enabled)?;
    let constraint = cx.model.constraint.clone();
    cx.manager.and(&constraint, &disabled).map(Some)
}

/// Check the assertion of a single-action test on every successor.
/// A deadlock in the preparation predicate has a one-state witness.
/// The assertion is deliberately not checked on the preparation, nor
/// is the action run again from its successors.
///
/// # Errors
/// Refuses an empty preparation, additional model roles or an assertion
/// that cannot be evaluated on every successor. A bound or resource
/// refusal is never a successful test.
///
/// ```no_run
/// # fn run(input: &dive_symbolic::SymbolicInput) -> Result<(), dive_symbolic::Error> {
/// let limits = dive_symbolic::Limits::default();
/// let failure = dive_symbolic::path::test_action(input, &limits)?;
/// # let _ = failure;
/// # Ok(())
/// # }
/// ```
pub fn test_action(input: &SymbolicInput, limits: &Limits) -> Result<Option<Trace>, Error> {
    require(
        input.invariants.len() == 1
            && input.check_deadlock
            && input.constraints.is_empty()
            && input.action_constraints.is_empty()
            && input.init_properties.is_empty()
            && input.step_properties.is_none()
            && input.temporal.is_empty()
            && input.specification.is_none(),
        "single-action test needs one state assertion and no other properties or constraints",
    )?;
    crate::over_layouts(input, limits, |cx| {
        let initial = cx.model.initial.clone();
        require(
            !cx.manager.is_false(&initial),
            "single-action preparation has no states",
        )?;
        cx.model.check_action_partials(cx.manager, &initial)?;
        // Grow an escaping layout before deciding enabledness. An
        // out-of-layout action is still a step.
        let next = image(cx, &initial, Stage::Layer).map_err(Error::from)?;
        let disabled = deadlocked(cx)?
            .ok_or_else(|| Error::Bug("missing action deadlock check".to_owned()))?;
        let blocked = cx.manager.and(&initial, &disabled)?;
        if !cx.manager.is_false(&blocked) {
            return dialect::witness(cx, &[initial], &blocked, &Ending::Deadlock).map(Some);
        }
        require(
            !cx.manager.is_false(&next),
            "single-action test found no successor",
        )?;
        cx.model.check_invariant_partials(cx.manager, &next)?;
        let properties = cx.model.properties.clone();
        require(
            properties.len() == 1,
            "single-action test lost its state assertion",
        )?;
        let layers = [initial, next];
        let Some((_, candidate)) = violated(cx, &layers, &layers[1], &properties)? else {
            return Ok(None);
        };
        candidate
            .map(Some)
            .ok_or_else(|| Error::Bug("missing action counterexample".to_owned()))
    })
}

/// The answer of the bound `depth` whose layer admits `admitted`.
fn completed_bound(cx: &mut Cx<'_>, admitted: &Bdd, depth: u32) -> Result<Json, Error> {
    let states = count::state_count(cx, admitted)?;
    let executions = if states.is_zero() { "unsat" } else { "sat" };
    let bound = Json::object([
        ("path_bound", Json::from(u64::from(depth))),
        ("admitted_states", Json::from(Count(states))),
        ("bad_prefix", Json::from("unsat")),
        ("executions", Json::from(executions)),
    ]);
    let bound = temporal::unchecked(bound, &cx.model.doc.temporal);
    if let Some(progress) = &cx.limits.path_progress {
        progress.bounds().push(bound.clone());
    }
    Ok(bound)
}

/// The answer of a path that ends in `bad` of its last layer: the failing
/// row and its candidate.
fn found(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    bad: &Bdd,
    ending: &Ending,
) -> Result<(Row, Option<Trace>), Error> {
    let (mut row, trace) = search::failure(cx, layers, bad, ending, false)?;
    row.insert("path_depth", layers.len() - 1);
    Ok((row, trace))
}

/// The `success` row of a model with no behavior, either because there are no
/// initial states or because the constraint excludes them all. The caller checked
/// their invariants and partial operators. No bound or induction is left
/// to ask.
fn no_behavior(cx: &mut Cx<'_>, layers: &[Bdd], completed: &[Json]) -> Result<Option<Row>, Error> {
    let initial = layers
        .first()
        .ok_or_else(|| Error::Bug("a path without layers".to_owned()))?;
    let constraint = cx.model.constraint.clone();
    let survivors = cx.manager.and(initial, &constraint)?;
    if !cx.manager.is_false(&survivors) {
        return Ok(None);
    }
    let mut row = Row::new();
    row.insert("verdict", "success")
        .insert("distinct", 0_u64)
        .insert("generated", Count(cx.model.initial_generated.clone()))
        .insert("depth", u64::from(!cx.manager.is_false(initial)))
        .insert("completed_bounds", Json::Array(completed.to_vec()))
        .insert("model_proved", true);
    Ok(Some(row))
}

/// Completed bounds of the current layout of one path check.
/// Clones observe the same query. A retry discards the previous trial.
/// The supervisor can read this after stopping a worker, even if the
/// worker has not returned from a long operation yet.
#[derive(Clone, Debug, Default)]
pub struct Progress(Arc<Mutex<Vec<Json>>>, Arc<Mutex<Option<Held>>>);

/// A temporal violation found while a search that can only replace it, by one
/// that TLC reports first or by a smaller one, still runs.
#[derive(Clone, Debug)]
pub struct Held {
    /// Its row, without the completed bounds.
    pub row: Row,
    /// The counterexample candidate.
    pub trace: Json,
    /// What the candidate ends in.
    pub ending: Ending,
}

impl Progress {
    /// Takes the violation the current layout has, if any.
    #[must_use]
    pub fn take_held(&self) -> Option<Held> {
        self.held().take()
    }

    /// Whether the current layout has one.
    #[must_use]
    pub fn holds(&self) -> bool {
        self.held().is_some()
    }

    fn held(&self) -> MutexGuard<'_, Option<Held>> {
        self.1.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Keeps the violation `row` and `trace` report. One that is not `settled`
    /// does not replace another.
    fn hold(&self, row: &Row, trace: &Trace, settled: bool) {
        let mut held = self.held();
        if settled || held.is_none() {
            *held = Some(Held {
                row: row.clone(),
                trace: trace.to_json(),
                ending: trace.ending.clone(),
            });
        }
    }

    /// A snapshot in the same format as the row's `completed_bounds`.
    #[must_use]
    pub fn completed(&self) -> Vec<Json> {
        self.bounds().clone()
    }

    fn bounds(&self) -> MutexGuard<'_, Vec<Json>> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    pub(crate) fn clear(&self) {
        self.bounds().clear();
        self.held().take();
    }

    fn replace(&self, bounds: &[Json]) {
        self.bounds().clear();
        self.bounds().extend_from_slice(bounds);
    }
}

/// The layers, the bounds they answer and the induction step:
/// `bounded_path`'s `solve`. Returns the row, a counterexample candidate and the seconds of
/// each completed depth.
fn layers(
    cx: &mut Cx<'_>,
    query: &Query<'_>,
    clock: &mut dyn FnMut() -> f64,
    example: Option<&mut Option<Json>>,
) -> Result<(Row, Option<Trace>, Vec<f64>), TrialError> {
    let initial = cx.model.initial.clone();
    let (bounds, last) = query.layer_bounds()?;
    let mut layers = vec![initial];
    let mut answers = temporal::Bounds::default();
    let mut timings = Vec::new();
    let deadlocked = deadlocked(cx)?;
    for depth in 0..=last {
        cx.limits.check()?;
        let started = clock();
        let admitted = match next_layer(cx, &mut layers, depth, deadlocked.as_ref()) {
            Ok(Layer::Safe(admitted)) => admitted,
            ended => {
                // A smaller bound can still wait for its temporal answer.
                // What ended the search stands if that has no violation.
                if ended.as_ref().err().is_none_or(is_answer) {
                    match answers.settle(cx, &layers) {
                        Ok(Some((row, trace))) => return Ok((row, trace, timings)),
                        Err(error @ Error::Bug(_)) => return Err(error.into()),
                        Ok(None) | Err(_) => {}
                    }
                }
                let Layer::Unsafe(mut row, trace) = ended? else {
                    return Err(Error::Bug("a safe layer ended the path".to_owned()).into());
                };
                row.insert("completed_bounds", Json::Array(answers.completed))
                    .insert("model_proved", false);
                return Ok((row, trace, timings));
            }
        };
        let bound = if bounds.binary_search(&depth).is_ok() {
            Some(completed_bound(cx, &admitted, depth)?)
        } else {
            None
        };
        // Induction can take the layers beyond the largest bound.
        let ask = depth == last || bounds.last() == Some(&depth);
        if let Some((row, trace)) = answers.add(cx, &layers, bound, ask)? {
            return Ok((row, trace, timings));
        }
        timings.push(((clock() - started) * 1e9).round() / 1e9);
    }
    let (row, trace) = within(cx, query, &layers, answers, deadlocked.as_ref(), example)?;
    Ok((row, trace, timings))
}

/// What the safety checks of a layer find.
enum Layer {
    /// Nothing. The states of the layer inside the constraint.
    Safe(Bdd),
    /// A failing row without its completed bounds, and the candidate.
    Unsafe(Row, Option<Trace>),
}

/// Whether `error` says something of the model at this depth. The others stop
/// the search or start it again.
fn is_answer(error: &Error) -> bool {
    matches!(
        error,
        Error::Refusal(_) | Error::FreePrime(_) | Error::ReachedPartial { .. }
    )
}

/// Adds the layer at `depth` to `layers`, and checks it.
fn next_layer(
    cx: &mut Cx<'_>,
    layers: &mut Vec<Bdd>,
    depth: u32,
    deadlocked: Option<&Bdd>,
) -> Result<Layer, Error> {
    let mut beyond = None;
    if depth > 0 {
        // Keeping the full exact-depth image preserves explicit
        // stuttering and revisits. Only admitted states take a step.
        let previous = layers
            .last()
            .cloned()
            .ok_or_else(|| Error::Bug("a path without layers".to_owned()))?;
        let next = image(cx, &previous, Stage::Layer)?;
        beyond = rejected(cx, &previous)?;
        layers.push(next);
    }
    last_layer(cx, layers, depth, beyond.as_ref(), deadlocked)
}

/// The safety checks of the last of `layers`, at `depth`. `beyond` holds the
/// states the constraint rejected before it.
fn last_layer(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    depth: u32,
    beyond: Option<&Bdd>,
    deadlocked: Option<&Bdd>,
) -> Result<Layer, Error> {
    let layer = layers
        .last()
        .cloned()
        .ok_or_else(|| Error::Bug("a path without layers".to_owned()))?;
    let properties = cx.model.properties.clone();
    let seen = with_rejected(cx, &layer, beyond)?;
    // TLC reads the invariants of a state as it adds it, and fails on
    // a partial operator there before any of its invariants is judged.
    cx.model
        .check_invariant_partials(cx.manager, &seen)
        .map_err(|error| error.at_layer(layers.len()))?;
    if let Some((mut row, trace)) = violated(cx, layers, &seen, &properties)? {
        row.insert("path_depth", u64::from(depth));
        return Ok(Layer::Unsafe(row, trace));
    }
    // After the layer's invariants.
    if let Some((ending, target)) = broken_property(cx, layers, &layer)? {
        let (row, trace) = found(cx, layers, &target, &ending)?;
        return Ok(Layer::Unsafe(row, trace));
    }
    // Every admitted state of the layer, the last one too, is one whose
    // actions TLC evaluates: after the layer's invariants, before
    // anything it reports from the layer's steps.
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(&layer, &constraint)?;
    if let Some(progress) = &cx.limits.search_progress {
        progress.path_layer(depth, cx.manager);
    }
    cx.model
        .check_action_partials(cx.manager, &admitted)
        .map_err(|error| error.at_layer(layers.len()))?;
    if let Some(deadlocked) = deadlocked {
        let bad = cx.manager.and(&layer, deadlocked)?;
        if !cx.manager.is_false(&bad) {
            // TLC reads the invariants of a successor while it still
            // expands the layer, so an evaluation error there and the
            // deadlock come in its search order, which is not ported.
            if !cx.model.invariant_partials.is_empty() {
                let mut successors = schedule::forward(cx, &admitted)?;
                if let Some(beyond) = search::rejected_successors(cx, &admitted)? {
                    successors = cx.manager.or(&successors, &beyond)?;
                }
                cx.model.check_invariant_partials(cx.manager, &successors)?;
            }
            let (row, trace) = found(cx, layers, &bad, &Ending::Deadlock)?;
            return Ok(Layer::Unsafe(row, trace));
        }
    }
    Ok(Layer::Safe(admitted))
}

/// What the row says once no layer up to the last has a violation: the bounds,
/// then the induction step.
fn within(
    cx: &mut Cx<'_>,
    query: &Query<'_>,
    layers: &[Bdd],
    answers: temporal::Bounds,
    deadlocked: Option<&Bdd>,
    example: Option<&mut Option<Json>>,
) -> Result<(Row, Option<Trace>), TrialError> {
    let searched = answers.searched();
    let completed = answers.completed;
    if let Some(mut row) = no_behavior(cx, layers, &completed)? {
        if !cx.model.doc.temporal.is_empty() {
            // Each holds of the behaviors there are: none.
            row.insert(
                "completed_bounds",
                Json::Array(temporal::answered(completed)),
            )
            .insert(
                "temporal_properties",
                temporal::names(&cx.model.doc.temporal),
            );
        }
        return Ok((row, None));
    }
    let live = !cx.model.doc.temporal.is_empty();
    let admitted_last = completed
        .last()
        .and_then(|bound| bound.get("admitted_states"))
        .and_then(Json::as_int)
        .is_some_and(|states| !states.is_zero());
    let mut row = Row::new();
    row.insert(
        "verdict",
        if admitted_last {
            "bounded-safe"
        } else {
            "executions-too-short"
        },
    )
    .insert("completed_bounds", Json::Array(completed))
    .insert("model_proved", false);
    if live {
        // The claim is what the last search covered, whatever was asked.
        let searched = searched
            .ok_or_else(|| Error::Bug("a temporal property was not searched".to_owned()))?;
        row.insert(
            "temporal_bound",
            temporal::bounded(&cx.model.doc.temporal, searched),
        );
    }
    if let Some(length) = query.induction() {
        let step = induction_step(cx, length, deadlocked)?;
        let proved = step.get("step").and_then(Json::as_str) == Some("unsat");
        row.insert("induction", step)
            // The step proves the safety obligations. A temporal property is
            // only checked within the bound.
            .insert("model_proved", proved && !live)
            .insert(
                "verdict",
                if proved {
                    "inductive-safety"
                } else {
                    "induction-inconclusive"
                },
            );
    }
    if let Some(slot) = example {
        *slot = crate::witness::example(cx, layers)?;
    }
    Ok((row, None))
}

/// Binds `input` with the path dialect and answers `query`: everything of
/// `bounded_path`'s `check` that needs no file. `clock` reads seconds from
/// any fixed origin; the engine reads no clock of its own.
///
/// The layout is `query.type_invariant` when one is given. Otherwise it is
/// the first configured invariant that binds as a layout. If none binds, a
/// source leaves the chosen layout, or a partial operator fails only during
/// the induction step, the check uses a layout inferred from `Init`.
/// The answer's `layout` says which. Under symmetry every layout must
/// support the group proof, so there is no inferred fallback.
///
/// # Errors
///
/// A refusal of [`admit`], of the bind or of a layer ([`OUTSIDE_LAYOUT`]),
/// a stop, or the witness reconstruction's error.
pub fn check(
    manager: &mut Manager,
    input: &SymbolicInput,
    query: &Query<'_>,
    limits: &Limits,
    clock: &mut dyn FnMut() -> f64,
) -> Result<Answer, Error> {
    check_with_example(manager, input, query, limits, clock, false)
}

/// Like [`check`], optionally backtracking an example from the last
/// admitted layer when no counterexample was found. The caller must
/// independently validate either kind of trace.
///
/// # Errors
/// As [`check`], also if the example cannot be reconstructed.
///
/// ```no_run
/// # fn run(input: &dive_symbolic::SymbolicInput, query: &dive_symbolic::path::Query<'_>)
/// # -> Result<(), dive_symbolic::Error> {
/// let limits = dive_symbolic::Limits::default();
/// let mut manager = dive_symbolic::bdd::Manager::new(&limits)?;
/// let answer = dive_symbolic::path::check_with_example(
///     &mut manager, input, query, &limits, &mut || 0.0, true)?;
/// # let _ = answer;
/// # Ok(())
/// # }
/// ```
pub fn check_with_example(
    manager: &mut Manager,
    input: &SymbolicInput,
    query: &Query<'_>,
    limits: &Limits,
    clock: &mut dyn FnMut() -> f64,
    capture: bool,
) -> Result<Answer, Error> {
    execute(
        manager,
        input,
        query,
        limits,
        clock,
        Mode::Check { capture },
    )
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Check { capture: bool },
    Simulate(i64),
    Enumerate(Enumeration<'a>),
}

/// Samples a single path through the BDD relation. A sampled behavior or
/// counterexample must be independently validated. No bound is proved.
/// The same seed repeats the walk for a fixed model, layout and build.
///
/// # Errors
///
/// As [`check`], also for multiple bounds, induction or an empty initial set.
///
/// ```no_run
/// # fn run(input: &dive_symbolic::SymbolicInput, query: &dive_symbolic::path::Query<'_>)
/// # -> Result<(), dive_symbolic::Error> {
/// let limits = dive_symbolic::Limits::default();
/// let mut manager = dive_symbolic::bdd::Manager::new(&limits)?;
/// let answer = dive_symbolic::path::simulate(
///     &mut manager, input, query, &limits, &mut || 0.0, 123)?;
/// # let _ = answer;
/// # Ok(())
/// # }
/// ```
pub fn simulate(
    manager: &mut Manager,
    input: &SymbolicInput,
    query: &Query<'_>,
    limits: &Limits,
    clock: &mut dyn FnMut() -> f64,
    seed: i64,
) -> Result<Answer, Error> {
    require(
        query.bounds.len() == 1 && query.k_induction.is_none(),
        "symbolic simulation requires one bound without induction",
    )?;
    require(
        input.temporal.is_empty(),
        "symbolic simulation with temporal properties",
    )?;
    execute(manager, input, query, limits, clock, Mode::Simulate(seed))
}

/// Which distinct counterexamples to collect from a bounded path check.
#[derive(Clone, Copy, Debug)]
pub struct Enumeration<'a> {
    /// Stop after finding this many different paths.
    pub limit: u32,
    /// Optional state variable or state operator compared at every depth.
    pub view: Option<&'a str>,
}

/// Collects the shortest different paths ending in a failed invariant,
/// initial property or deadlock. The caller must independently replay each.
///
/// # Errors
///
/// As [`check`], also for incompatible proof options, action properties,
/// invalid views, and view values with no supported equality.
///
/// ```no_run
/// # fn collect(input:&dive_symbolic::SymbolicInput, query:&dive_symbolic::path::Query<'_>) -> Result<(),dive_symbolic::Error> {
/// use dive_symbolic::{Limits,bdd::Manager,path};
/// let limits=Limits::default();
/// let mut manager=Manager::new(&limits)?;
/// let answer=path::enumerate(&mut manager,input,query,&limits,&mut || 0.0,
///     path::Enumeration {limit:3,view:Some("Observed")})?;
/// # let _ = answer;
/// # Ok(())
/// # }
/// ```
pub fn enumerate(
    manager: &mut Manager,
    input: &SymbolicInput,
    query: &Query<'_>,
    limits: &Limits,
    clock: &mut dyn FnMut() -> f64,
    options: Enumeration<'_>,
) -> Result<Answer, Error> {
    require(
        options.limit > 0 && query.bounds.len() == 1 && query.k_induction.is_none(),
        "counterexample enumeration requires a positive limit and one bound without induction",
    )?;
    require(
        input.step_properties.as_ref().is_none_or(Vec::is_empty)
            && input.action_constraints.is_empty(),
        "counterexample enumeration with action properties or action constraints",
    )?;
    require(
        input.temporal.is_empty(),
        "counterexample enumeration with temporal properties",
    )?;
    execute(
        manager,
        input,
        query,
        limits,
        clock,
        Mode::Enumerate(options),
    )
}

fn execute(
    manager: &mut Manager,
    input: &SymbolicInput,
    query: &Query<'_>,
    limits: &Limits,
    clock: &mut dyn FnMut() -> f64,
    mode: Mode<'_>,
) -> Result<Answer, Error> {
    limits.discard_bounds();
    admit(input)?;
    if let Some(type_invariant) = query.type_invariant {
        let started = clock();
        let dialect = Box::new(PathDialect);
        let mut bound = match bind_path(
            manager,
            input,
            Some(type_invariant),
            dialect,
            (SEARCH_BIT_LIMIT, false),
            limits,
        ) {
            Ok(bound) => bound,
            // The configured predicate can omit a variable, for example
            // the control location of a process. It remains an invariant
            // over the inferred layout. A missing requested name is an
            // input error and must not turn into an inferred query.
            Err(refusal)
                if refusal.is_unsupported()
                    && input
                        .invariants
                        .iter()
                        .any(|inv| inv.name == type_invariant) =>
            {
                fresh(manager, &mut 1, limits)?;
                let refused = Rc::default();
                return match inferred(manager, input, query, limits, clock, mode, &refused) {
                    Err(error) if error.is_unsupported() => {
                        Err(both(input, refusal, error, &refused))
                    }
                    done => done.map(|answer| answer.laid_out(INFERRED_LAYOUT.to_owned())),
                };
            }
            Err(error) => return Err(error),
        };
        match answer(manager, &mut bound, query, limits, clock, started, mode) {
            // A reached step leaves the named layout, which may break the
            // invariant that declares it: the inferred layout decides (#2024).
            Err(TrialError::Other(Error::LeavesLayout(_))) if input.symmetry.is_none() => {
                drop(bound);
                fresh(manager, &mut 1, limits)?;
                return inferred(manager, input, query, limits, clock, mode, &Rc::default())
                    .map(|answer| answer.laid_out(INFERRED_LAYOUT.to_owned()));
            }
            done => {
                return done
                    .map_err(Error::from)
                    .map(|answer| answer.laid_out(format!("{INVARIANT_LAYOUT}{type_invariant}")));
            }
        }
    }
    // A configured invariant that declares one finite bound for every state
    // variable is the layout, in configuration order; one that does not
    // bind is passed over. Every layout after the first is bound in a
    // manager of its own.
    let mut binds = 0;
    let (mut refusal, mut declared) = (None, None);
    for invariant in &input.invariants {
        fresh(manager, &mut binds, limits)?;
        let started = clock();
        let dialect = Box::new(PathDialect);
        let mut bound = match bind_path(
            manager,
            input,
            Some(&invariant.name),
            dialect,
            (SEARCH_BIT_LIMIT, false),
            limits,
        ) {
            Ok(bound) => bound,
            Err(error) if error.is_unsupported() => {
                // A later safety predicate may fail as a layout itself.
                // Preserve the reason that the first candidate failed. Only
                // the invariant with the default name is a declaration
                // whatever it says.
                if invariant.name == DEFAULT_TYPE_INVARIANT {
                    declared.get_or_insert(error.clone());
                }
                refusal.get_or_insert(error);
                continue;
            }
            Err(error) => return Err(error),
        };
        match answer(manager, &mut bound, query, limits, clock, started, mode) {
            // After a partial operator in induction the base layers have
            // completed. The inferred layout must check them again and
            // establish its own induction step.
            Err(TrialError::Other(Error::LeavesLayout(_)) | TrialError::InductionPartial(_))
                if input.symmetry.is_none() =>
            {
                break;
            }
            done => {
                return done.map_err(Error::from).map(|answer| {
                    answer.laid_out(format!("{INVARIANT_LAYOUT}{}", invariant.name))
                });
            }
        }
    }
    if input.symmetry.is_some() {
        return Err(refusal.unwrap_or_else(|| Error::refusal(SYMMETRY)));
    }
    fresh(manager, &mut binds, limits)?;
    let refused = Rc::default();
    match inferred(manager, input, query, limits, clock, mode, &refused) {
        // The caller can confirm a failure in a reached state in the source
        // model, so that one stands alone.
        Err(error) if error.is_unsupported() && !matches!(error, Error::ReachedPartial { .. }) => {
            Err(match declared {
                Some(declared) => both(input, declared, error, &refused),
                None => error,
            })
        }
        done => done.map(|answer| answer.laid_out(INFERRED_LAYOUT.to_owned())),
    }
}

/// The refusal of a query whose configured layout failed with `declared` and
/// whose inferred layout failed with `error`, where `refused` says.
fn both(
    input: &SymbolicInput,
    declared: Error,
    error: Error,
    refused: &RefCell<Option<Refused>>,
) -> Error {
    let location = refused
        .borrow()
        .as_ref()
        .and_then(|refused| refused.location(&input.ir, &error));
    Unanswered { error, location }.after(declared)
}

/// Replaces `manager` with a new one unless no layout was bound in it yet,
/// and counts the bind about to begin.
///
/// # Errors
///
/// The new manager's refusal of `limits`.
fn fresh(manager: &mut Manager, binds: &mut usize, limits: &Limits) -> Result<(), Error> {
    limits.discard_bounds();
    if *binds > 0 {
        *manager = Manager::new(limits)?;
    }
    *binds += 1;
    Ok(())
}

/// [`check`] over an inferred layout. Each trial binds the relation over
/// its layout and answers the query. A trial ends the check unless an
/// admitted source state takes an action that leaves the layout
/// ([`OUTSIDE_LAYOUT`]): the layers before that source are exact, since
/// every action of a source is recorded on its exact guard. The next trial
/// grows the layout by the recorded escapes ([`infer::grow_path_layout`]), up to
/// [`infer::TRIALS`] trials, or one for each step of the longest path.
fn inferred(
    manager: &mut Manager,
    input: &SymbolicInput,
    query: &Query<'_>,
    limits: &Limits,
    clock: &mut dyn FnMut() -> f64,
    mode: Mode<'_>,
    refused: &Rc<RefCell<Option<Refused>>>,
) -> Result<Answer, Error> {
    let mut layout = None;
    let mut escaped = infer::Escapes::new();
    // A counter grows its layout by one value a trial, and a path of `k`
    // steps meets `k` new values. The budget for large values ends the
    // growth of a field past `FIELD_LIMIT`.
    let longest = query
        .bounds
        .iter()
        .copied()
        .chain(query.k_induction)
        .max()
        .unwrap_or(0);
    let longest = usize::try_from(longest).unwrap_or(usize::MAX);
    let trials = infer::TRIALS.max(longest.saturating_add(2).min(ALTERNATIVES));
    for _ in 0..trials {
        // Each trial builds its own relation; the row reports the last one,
        // as `bounded_path.py` does.
        let started = clock();
        let mut bound = bind_inferred(
            manager,
            input,
            Trial {
                renamings: None,
                layout: layout.take(),
                reached_only: query.k_induction.is_none(),
                state_bits: SEARCH_BIT_LIMIT,
                conjuncts: false,
            },
            refused,
            limits,
        )?;
        match answer(manager, &mut bound, query, limits, clock, started, mode) {
            Err(TrialError::Other(Error::LeavesLayout(_))) => limits.discard_bounds(),
            done => return done.map_err(Error::from),
        }
        escaped = bound
            .dialect
            .as_any()
            .downcast_ref::<InferredPathDialect>()
            .ok_or_else(|| Error::Bug("an inferred path bind without its dialect".to_owned()))?
            .escapes
            .borrow()
            .clone();
        if escaped.is_empty() {
            return Err(Error::LeavesLayout(LayoutExit::PathSource));
        }
        let Bound { model, dialect } = &mut bound;
        let ir = Arc::clone(&model.doc.ir);
        let mut cx = Cx::new(&ir, manager, model, &**dialect, limits);
        layout = Some(infer::grow_path_layout(&mut cx, &escaped)?);
    }
    // The last trial stopped at a source outside its layout, in its layers
    // or its induction step; the give-up is reported at that stage, as
    // `bounded_path.py` gives up there.
    Err(infer::gave_up(&escaped))
}

/// What one trial over an inferred layout binds.
pub(crate) struct Trial<'a> {
    /// The configured group, for a caller that counts its orbits. Without it
    /// a configured symmetry needs a declared layout.
    pub(crate) renamings: Option<&'a Renamings>,
    /// The grown layout; `None` reads it from `Init`.
    pub(crate) layout: Option<Types>,
    /// Whether only the escapes of reached layers grow the layout.
    pub(crate) reached_only: bool,
    /// The most state bits the layout may use.
    pub(crate) state_bits: u32,
    /// [`Plan::conjuncts`].
    pub(crate) conjuncts: bool,
}

/// Keep the fixed function layout first. A sequence introduces variable
/// lengths, which would make some fixed-size maps partial. On a tuple
/// assignment try a sequence. If an integer domain can have gaps, try
/// independent slots. Each variable is retried at most once per shape.
pub(crate) fn bind_inferred(
    manager: &mut Manager,
    input: &SymbolicInput,
    trial: Trial<'_>,
    refused: &Rc<RefCell<Option<Refused>>>,
    limits: &Limits,
) -> Result<Bound, Error> {
    let Trial {
        renamings,
        layout,
        reached_only,
        state_bits,
        conjuncts,
    } = trial;
    let plan = (state_bits, conjuncts);
    let sequences = Rc::new(RefCell::new(BTreeSet::new()));
    let layout = layout.map(Rc::new);
    let reshaped = Rc::new(RefCell::new(Vec::new()));
    // The model is bound as if no symmetry were configured. Its orbits
    // count only once each generator is proved to preserve it.
    let unlabeled = renamings.map(|_| SymbolicInput {
        symmetry: None,
        ..input.clone()
    });
    let document = unlabeled.as_ref().unwrap_or(input);
    let count = || sequences.borrow().len() + reshaped.borrow().len();
    loop {
        let trial = InferredPathDialect::over(
            layout.clone(),
            reached_only,
            Rc::clone(&sequences),
            Rc::clone(&reshaped),
            Rc::clone(refused),
            renamings.is_some(),
        );
        *refused.borrow_mut() = None;
        let before = count();
        let result = bind_path(manager, document, None, Box::new(trial), plan, limits);
        if !matches!(result, Err(Error::Refusal(_))) || count() == before {
            let mut bound = result?;
            if let Some(renamings) = renamings {
                renamings.prove(manager, &mut bound, limits)?;
            }
            return Ok(bound);
        }
    }
}

/// Binds `input` with `dialect` for a path query, over a layout of at most
/// `state_bits` bits. `conjuncts` is [`Plan::conjuncts`].
pub(crate) fn bind_path(
    manager: &mut Manager,
    input: &SymbolicInput,
    type_invariant: Option<&str>,
    dialect: Box<dyn Dialect>,
    (state_bits, conjuncts): (u32, bool),
    limits: &Limits,
) -> Result<Bound, Error> {
    let request = bind::Request {
        input,
        type_invariant,
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    if input.symmetry.is_some() {
        // Prove the configured group preserves Init, every predicate and
        // the multiset of steps. The exhaustive binder retries with value
        // permutations when index renaming cannot represent the group.
        // The exact-depth layers and witnesses retain the original names.
        return bind::step(manager, &request, limits);
    }
    let plan = Plan {
        order_by_path: false,
        table_order: Some(TableOrder::Inner),
        state_bit_limit: state_bits,
        conjuncts,
    };
    bind::source_model(manager, &request, dialect, &plan, limits)
}

/// The layers and induction step of `query` on a bound relation.
fn answer(
    manager: &mut Manager,
    bound: &mut Bound,
    query: &Query<'_>,
    limits: &Limits,
    clock: &mut dyn FnMut() -> f64,
    started: f64,
    mode: Mode<'_>,
) -> Result<Answer, TrialError> {
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(&ir, manager, &mut bound.model, &*bound.dialect, limits);
    // The relation's partitions are built once, for every layer and the
    // induction step.
    let relation_actions = search::actions(&mut cx)?.len();
    let built = clock();
    let mut example = None;
    let mut additional = Vec::new();
    let (result, trace, depth_seconds) = match mode {
        Mode::Check { capture } => layers(&mut cx, query, clock, capture.then_some(&mut example))?,
        Mode::Enumerate(options) => {
            enumerate::collect(&mut cx, query.bounds[0], options, clock, &mut additional)?
        }
        Mode::Simulate(seed) => {
            simulation::walk(&mut cx, seed, query.bounds[0], clock, &mut example)?
        }
    };
    let finished = clock();
    Ok(Answer {
        result,
        trace,
        additional,
        example,
        state_bits: cx.model.width,
        relation_actions,
        active_properties: cx
            .model
            .properties
            .iter()
            .map(|(name, _)| name.clone())
            .collect(),
        relation_build_seconds: built - started,
        depth_seconds,
        query_seconds: finished - built,
        layout: String::new(),
    })
}

/// Answers `query`: the row, and a counterexample candidate when a bound
/// is violated. The row's `query` binds no source files and every timing is
/// zero; `dive-api` reads the files, the clock and the receipts
/// ([`check`]).
///
/// # Errors
///
/// As [`check`].
pub fn solve(
    manager: &mut Manager,
    input: &SymbolicInput,
    query: &Query<'_>,
    limits: &Limits,
) -> Result<(Row, Option<Trace>), Error> {
    let answer = check(manager, input, query, limits, &mut || 0.0)?;
    let binding = binding(input, query, &[])?;
    let mut row = answer.result.clone();
    for (key, value) in answer.tail(&binding).iter() {
        row.insert(key, value.clone());
    }
    Ok((row, answer.trace))
}

#[cfg(test)]
mod tests {
    use super::{Json, python_equal, read_receipt};

    fn parsed(text: &str) -> Json {
        read_receipt(text.as_bytes()).unwrap_or(Json::Null)
    }

    #[test]
    fn values_compare_as_python_compares_them() {
        for (left, right, equal) in [
            ("1", "1.0", true),
            ("true", "1", true),
            ("false", "0.0", true),
            ("1", "1.5", false),
            ("NaN", "NaN", false),
            (
                "123456789012345678901234567890",
                "123456789012345678901234567890",
                true,
            ),
            ("9007199254740993", "9007199254740992.0", false),
            (
                "{\"a\": 1, \"b\": [2]}",
                "{\"b\": [2.0], \"a\": true}",
                true,
            ),
            ("{\"a\": 1}", "{\"a\": 1, \"b\": 2}", false),
            ("[1, 2]", "[1]", false),
            ("null", "0", false),
            ("\"1\"", "1", false),
        ] {
            assert_eq!(
                python_equal(&parsed(left), &parsed(right)),
                equal,
                "{left} == {right}"
            );
        }
    }

    #[test]
    fn an_unreadable_receipt_is_named() {
        let refused = read_receipt(b"{").map_err(|error| error.to_string());
        assert!(
            refused
                .as_ref()
                .is_err_and(|reason| reason.starts_with("unreadable path receipt: ")),
            "{refused:?}"
        );
        let large = vec![b' '; crate::predicate::MAX_BYTES + 1];
        assert_eq!(
            read_receipt(&large).map_err(|error| error.to_string()),
            Err(super::RECEIPT_FILE_LIMIT.to_owned())
        );
    }
}
