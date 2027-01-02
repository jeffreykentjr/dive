//! Value-permutation symmetry: the `permuted` dialect.
//!
//! When swapping index bits cannot represent the group action, the model
//! is bound without symmetry and each generator is proved to preserve it
//! as a permutation of encoded values. Counts are then orbit counts over
//! the whole group. The dialect overrides `counts` and
//! `same_encoding_and_admission`.
//!
//! Ported from `scripts/symbolic/engine.py` (`PermutedModel`).

#![allow(
    clippy::mutable_key_type,
    reason = "a diagram handle hashes by its node, which never changes; the interior mutability is the manager's root table"
)]

use std::any::Any;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use dive_bdd::{BddNode, Var};
use num_bigint::BigUint;
use num_traits::Zero;

use crate::allocate::{self, Plan};
use crate::bdd::{Bdd, Bit, Manager};
use crate::bind::{self, Answered, Request, SEARCH_BIT_LIMIT};
use crate::count;
use crate::dialect::{self, Dialect};
use crate::error::{Coord, Error, require};
use crate::input::Symmetry;
use crate::limits::Limits;
use crate::model::{Bits, Bound, Counts, Cx, Effect, Path, Witnesses};
use crate::orbit::Orbit;
use crate::ordered::OrderedMap;
use crate::partition;
use crate::path::InferredPathDialect;
use crate::property::infer::{self, Escapes};
use crate::pyrepr::Key;
use crate::recheck;
use crate::symmetry::group::{self, Group, rename_value};
use crate::symmetry::index::ASYMMETRIC_PROPERTY;
use crate::value::Value;

/// The bit map of each group element, by permutation in sorted order: each
/// renamed coordinate with its Boolean function of the original state. A
/// coordinate the permutation fixes is left out, so the identity's map is
/// empty.
pub type Permutations = OrderedMap<Vec<usize>, Bits>;

/// The dialect of a model under value-permutation symmetry: Python's
/// `PermutedModel`.
///
/// ```
/// use dive_symbolic::dialect::Dialect;
/// use dive_symbolic::symmetry::permuted::Permuted;
///
/// let dialect = Permuted::default();
/// assert_eq!(dialect.kind(), "permuted");
/// assert!(dialect.permutations().is_empty());
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Permuted {
    permutations: Permutations,
}

impl Permuted {
    /// The bit map of every group element. Empty while the model is bound,
    /// complete once [`bind()`] returns it.
    #[must_use]
    pub fn permutations(&self) -> &Permutations {
        &self.permutations
    }

    /// The proved permutations of a model that permutes values, over a
    /// declared or an inferred layout.
    pub(crate) fn of(dialect: &dyn Dialect) -> Option<&Self> {
        let dialect = dialect.as_any();
        dialect.downcast_ref::<Self>().or_else(|| {
            dialect
                .downcast_ref::<InferredPathDialect>()
                .and_then(InferredPathDialect::permuted)
        })
    }

    /// Whether the model of `dialect` permutes values, proved or not yet.
    pub(crate) fn permutes(dialect: &dyn Dialect) -> bool {
        let dialect = dialect.as_any();
        dialect.is::<Self>()
            || dialect
                .downcast_ref::<InferredPathDialect>()
                .is_some_and(InferredPathDialect::permutes)
    }
}

/// Whether [`prove`] reads the bound model of `dialect`, which then keeps its
/// action witnesses as they are.
pub(crate) fn proves(dialect: &dyn Dialect) -> bool {
    Permuted::permutes(dialect) || dialect.as_any().is::<Orbit>()
}

/// The configured group of a document, with the renaming of each element.
pub(crate) struct Renamings {
    group: Group,
    mappings: Vec<(Vec<usize>, OrderedMap<String, String>)>,
}

impl Renamings {
    /// The verified group of `declaration`.
    pub(crate) fn new(declaration: &Symmetry) -> Result<Self, Error> {
        let group = group::finite_group(declaration)?;
        let mappings = group
            .permutations
            .iter()
            .map(|perm| (perm.clone(), group.mapping(perm)))
            .collect();
        Ok(Self { group, mappings })
    }

    /// `escapes` with every image of every alternative: a layout that is
    /// closed under the group stays closed when it grows by them.
    pub(crate) fn close(&self, escapes: &Escapes) -> Result<Escapes, Error> {
        let mut closed = Escapes::new();
        for (name, keys) in escapes.iter() {
            let mut seen = HashSet::new();
            let mut images = Vec::new();
            for key in keys {
                for (_, mapping) in &self.mappings {
                    let image = rename_value(key, mapping)?;
                    if seen.insert(image.clone()) {
                        images.push(image);
                    }
                }
            }
            closed.insert(name.clone(), images);
        }
        Ok(closed)
    }

    /// Proves that the group preserves `bound`, a model bound over an
    /// inferred layout from its document without the symmetry, and gives its
    /// dialect the orbit counts. The proof holds for this layout only: a
    /// grown one is bound and proved again.
    pub(crate) fn prove(
        &self,
        manager: &mut Manager,
        bound: &mut Bound,
        limits: &Limits,
    ) -> Result<(), Error> {
        bound.model.symmetry = true;
        let permutations = prove(manager, bound, &self.group, &self.mappings, limits)?;
        bound
            .dialect
            .as_any()
            .downcast_ref::<InferredPathDialect>()
            .ok_or_else(|| Error::Bug("an inferred bind without its dialect".to_owned()))?
            .proved(Permuted { permutations })
    }
}

impl Dialect for Permuted {
    fn kind(&self) -> &'static str {
        "permuted"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn counts(
        &self,
        cx: &mut Cx<'_>,
        states: &Bdd,
        symmetry: bool,
        initial_generated: &BigUint,
    ) -> Result<Option<Counts>, Error> {
        if !symmetry {
            return Ok(None);
        }
        orbit_counts(cx, &self.permutations, states, initial_generated).map(Some)
    }

    fn same_encoding_and_admission(
        &self,
        cx: &mut Cx<'_>,
        other: &Bound,
    ) -> Result<Option<bool>, Error> {
        let same_group = other
            .dialect
            .as_any()
            .downcast_ref::<Self>()
            .is_some_and(|previous| previous.permutations == self.permutations);
        if !same_group {
            return Ok(Some(false));
        }
        recheck::same_encoding_and_admission(cx, other).map(Some)
    }
}

/// Orbit counts by Burnside's lemma over the whole group: each element
/// fixes the states whose renamed coordinates equal their images.
fn orbit_counts(
    cx: &mut Cx<'_>,
    permutations: &Permutations,
    states: &Bdd,
    initial_generated: &BigUint,
) -> Result<Counts, Error> {
    let bits: Vec<Bit> = cx.model.variables().collect();
    let guards: Vec<Bdd> = cx
        .model
        .action_effects
        .iter()
        .map(|(guard, _)| guard.clone())
        .collect();
    let mut distinct = BigUint::zero();
    let mut generated = BigUint::zero();
    for rename in permutations.values() {
        // Intersect each fixed-coordinate equation with the states at once:
        // the unrestricted equality can be exponentially larger.
        let mut subset = states.clone();
        for (bit, value) in rename.iter() {
            cx.manager.check()?;
            let current = cx.manager.current(*bit)?;
            let equal = cx.manager.equiv(&current, value)?;
            subset = cx.manager.and(&subset, &equal)?;
            if cx.manager.is_false(&subset) {
                break;
            }
        }
        distinct += count::states(cx.manager, &subset, &bits)?;
        for run in guards.chunk_by(|left, right| left == right) {
            cx.manager.check()?;
            let enabled = cx.manager.and(&subset, &run[0])?;
            generated += count::states(cx.manager, &enabled, &bits)? * run.len();
        }
    }
    let size = BigUint::from(permutations.len());
    require(
        !size.is_zero() && (&distinct % &size).is_zero() && (&generated % &size).is_zero(),
        "incomplete symmetry orbits",
    )?;
    Ok(Counts {
        distinct: distinct / &size,
        generated: initial_generated + generated / &size,
    })
}

/// Binds `request` under value-permutation symmetry: the retry of
/// [`bind::step`]: the source pipeline through [`bind::source_model`] on the
/// document without its symmetry, then its own proof of each generator.
///
/// The group is verified first ([`group::finite_group`]). Under refinement
/// every learned member brings all its images. In the proofs, every generator maps each
/// variable's finite domain and every scalar alphabet onto itself, and
/// preserves `Init`, the constraint, the invariants and the multiset of
/// merged action witnesses.
///
/// # Errors
///
/// A refusal of the model (the group's, the source pipeline's, or
/// `asymmetric finite index domain or scalar alphabet`, `finite coordinate
/// domain is not closed under symmetry`, `unequal permuted scalar widths`,
/// `finite scalar alphabet is not closed under symmetry`, `unequal permuted
/// field types`, `asymmetric Init, constraint or invariant`, `asymmetric
/// action witnesses`), a stop, or [`Error::Grow`] under refinement.
pub fn bind(manager: &mut Manager, request: &Request<'_>, limits: &Limits) -> Result<Bound, Error> {
    bind_capped(manager, request, limits, (SEARCH_BIT_LIMIT, false), None)
}

/// As [`bind`], under a caller's layout width limit.
pub(crate) fn bind_capped(
    manager: &mut Manager,
    request: &Request<'_>,
    limits: &Limits,
    (state_bit_limit, conjuncts): (u32, bool),
    answered: Option<Answered<'_>>,
) -> Result<Bound, Error> {
    let Some(declaration) = &request.input.symmetry else {
        return Err(Error::Bug(
            "value-permutation symmetry without a configured symmetry".to_owned(),
        ));
    };
    // This entry point also accepts a request directly. The labeled
    // bind below clears symmetry before checking the document.
    request.input.require_unconstrained_actions()?;
    let group = group::finite_group(declaration)?;
    let mappings: Vec<(Vec<usize>, OrderedMap<String, String>)> = group
        .permutations
        .iter()
        .map(|perm| (perm.clone(), group.mapping(perm)))
        .collect();
    // Every retained network member needs all its images. An actual
    // emission outside the retained domain still forces another pass.
    let learned: Option<Vec<Coord>> = match request.learned {
        None => None,
        Some(learned) => {
            let mut seen = HashSet::new();
            let mut images = Vec::new();
            for coord in learned {
                for (_, mapping) in &mappings {
                    let image = Coord {
                        path: coord.path.clone(),
                        key: rename_value(&coord.key, mapping)?,
                    };
                    if seen.insert(image.clone()) {
                        images.push(image);
                    }
                }
            }
            Some(images)
        }
    };
    // Bind the labeled program. Expose quotient counts only after proving
    // that each generator preserves initial states, obligations and edges.
    let mut unlabeled = request.input.clone();
    unlabeled.symmetry = None;
    let inner = Request {
        input: &unlabeled,
        learned: learned.as_deref(),
        ..*request
    };
    let plan = Plan {
        order_by_path: request.order_by_path,
        table_order: None,
        state_bit_limit,
        conjuncts,
    };
    let dialect = Box::new(Permuted::default());
    let model = bind::build_model(manager, &inner, &*dialect, plan, limits, answered)?;
    let mut bound = Bound { model, dialect };
    bound.model.symmetry = true;
    bound.model.doc = request.input.clone();
    let permutations = prove(manager, &mut bound, &group, &mappings, limits)?;
    bound.dialect = Box::new(Permuted {
        permutations: permutations.clone(),
    });
    Ok(bound)
}

/// The proofs of `PermutedModel.__init__` after the source pipeline: each
/// generator's domains, every element's bit map, each generator's action on
/// the bound model.
pub(crate) fn prove(
    manager: &mut Manager,
    bound: &mut Bound,
    group: &Group,
    mappings: &[(Vec<usize>, OrderedMap<String, String>)],
    limits: &Limits,
) -> Result<Permutations, Error> {
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(&ir, manager, &mut bound.model, &*bound.dialect, limits);
    let mapping_of = |perm: &[usize]| {
        mappings
            .iter()
            .find(|(candidate, _)| candidate.as_slice() == perm)
            .map(|(_, mapping)| mapping)
            .ok_or_else(|| Error::Bug("a permutation outside the verified group".to_owned()))
    };
    let types: Vec<Value> = cx.model.types.values().cloned().collect();
    let whole: Vec<Value> = cx.model.whole_domains.values().cloned().collect();
    for perm in &group.generators {
        let mapping = mapping_of(perm)?;
        for domain in &types {
            verify_domain(&mut cx, domain, mapping)?;
        }
        for original in &whole {
            verify_domain(&mut cx, &Value::powerset(original.clone()), mapping)?;
        }
    }
    let mut permutations = Permutations::new();
    for (perm, mapping) in mappings {
        let renamed = bit_permutation(&mut cx, mapping)?;
        permutations.insert(perm.clone(), renamed);
    }
    for perm in &group.generators {
        let inverse = group::inverse(perm)
            .ok_or_else(|| Error::Bug("a generator without an inverse".to_owned()))?;
        let (Some(forward), Some(reverse)) = (permutations.get(perm), permutations.get(&inverse))
        else {
            return Err(Error::Bug(
                "a generator or its inverse outside the group".to_owned(),
            ));
        };
        verify_generator(&mut cx, forward, reverse)?;
    }
    cx.model.witnesses = None;
    Ok(permutations)
}

/// Refuses a finite bound whose keys the renaming does not map onto
/// themselves. A function with an empty set as its only possible output
/// has no encoded bits; its domain keys still form part of every concrete
/// state.
fn verify_domain(
    cx: &mut Cx<'_>,
    bound: &Value,
    mapping: &OrderedMap<String, String>,
) -> Result<(), Error> {
    // Iterate down a chain of function codomains, then check each level's
    // domain from the innermost out, as the Python recursion does.
    let mut levels = Vec::new();
    let mut current = bound.clone();
    while let Value::FunctionSpace(space) = &current {
        levels.push(space.domain.clone());
        let next = space.codomain.clone();
        current = next;
    }
    match &current {
        Value::PowerSet(set) => check_closed(cx, &set.domain, mapping)?,
        Value::RecordSpace(space) => {
            for (_, field) in &space.0 {
                cx.nested(|cx| verify_domain(cx, field, mapping))?;
            }
        }
        Value::SeqSpace(space) => check_closed(cx, &space.element, mapping)?,
        // Its fields are all scalars, which `bit_permutation` checks.
        Value::SparseSpace(_) => {}
        other => check_closed(cx, other, mapping)?,
    }
    for domain in levels.iter().rev() {
        check_closed(cx, domain, mapping)?;
    }
    Ok(())
}

/// Refuses a constant set the renaming does not map onto itself.
fn check_closed(
    cx: &mut Cx<'_>,
    values: &Value,
    mapping: &OrderedMap<String, String>,
) -> Result<(), Error> {
    let keys: HashSet<_> = dialect::static_set(cx, values)?.into_iter().collect();
    let renamed = keys
        .iter()
        .map(|key| rename_value(key, mapping))
        .collect::<Result<HashSet<_>, _>>()?;
    require(
        renamed == keys,
        "asymmetric finite index domain or scalar alphabet",
    )
}

/// Maps each output coordinate to its Boolean function of the original
/// state under the renaming `mapping`: Python's `bit_permutation`.
/// Coordinates the renaming fixes are left out. A scalar field whose
/// alternatives the renaming reorders is re-encoded bit by bit.
///
/// # Errors
///
/// A stop, or the refusals `finite coordinate domain is not closed under
/// symmetry`, `unequal permuted scalar widths`, `finite scalar alphabet is
/// not closed under symmetry` and `unequal permuted field types` for a
/// layout the renaming does not map onto itself.
pub fn bit_permutation(
    cx: &mut Cx<'_>,
    mapping: &OrderedMap<String, String>,
) -> Result<Bits, Error> {
    let layout: Vec<_> = cx
        .model
        .layout
        .iter()
        .map(|(path, leaf)| (path.clone(), leaf.clone()))
        .collect();
    let mut renamed = Bits::new();
    for (path, leaf) in layout {
        cx.manager.check()?;
        let mut dest = Vec::with_capacity(path.len());
        let mut keys = path.iter();
        if let Some(head) = keys.next() {
            dest.push(head.clone());
        }
        for key in keys {
            dest.push(rename_value(key, mapping)?);
        }
        let Some(other) = cx.model.layout.get(&dest).cloned() else {
            return Err(Error::refusal(
                "finite coordinate domain is not closed under symmetry",
            ));
        };
        require(
            leaf.bits.len() == other.bits.len(),
            "unequal permuted scalar widths",
        )?;
        let mut new_bits = Vec::with_capacity(leaf.bits.len());
        for bit in &leaf.bits {
            new_bits.push(cx.manager.current(*bit)?);
        }
        if let Some(choices) = &leaf.choices {
            let keys = choices
                .iter()
                .map(|key| rename_value(key, mapping))
                .collect::<Result<Vec<_>, _>>()?;
            let closed = other.choices.as_ref().is_some_and(|alternatives| {
                let left: HashSet<_> = keys.iter().collect();
                let right: HashSet<_> = alternatives.iter().collect();
                left == right
            });
            require(
                closed,
                "finite scalar alphabet is not closed under symmetry",
            )?;
            let alternatives = other.choices.clone().unwrap_or_default();
            if keys != alternatives {
                let recoded = recode(cx, &new_bits, &keys, &alternatives)?;
                new_bits = match past_length(cx, &path)? {
                    None => recoded,
                    Some(past) => new_bits
                        .iter()
                        .zip(&recoded)
                        .map(|(bit, value)| cx.manager.ite(&past, bit, value))
                        .collect::<Result<_, _>>()?,
                };
            }
        } else {
            require(other.choices.is_none(), "unequal permuted field types")?;
        }
        for (target, expr) in other.bits.iter().zip(new_bits) {
            if cx.manager.current(*target)? != expr {
                renamed.insert(*target, expr);
            }
        }
    }
    Ok(renamed)
}

/// The states in which the sequence that holds the field at `path` is too
/// short to use it; `None` for a field outside a structural sequence. Such a
/// field holds the first alternative of its layout, whatever that is, so a
/// renaming leaves it alone.
fn past_length(cx: &mut Cx<'_>, path: &Path) -> Result<Option<Bdd>, Error> {
    let Some(Key::Model(name)) = path.first() else {
        return Err(Error::Bug("a layout path without its variable".to_owned()));
    };
    let mut bound = cx
        .model
        .types
        .iter()
        .find(|(var, _)| cx.model.names.get(var.index()) == Some(name))
        .map(|(_, bound)| bound.clone());
    for (depth, step) in path.iter().enumerate().skip(1) {
        bound = match &bound {
            Some(Value::FunctionSpace(space)) => Some(space.codomain.clone()),
            Some(Value::RecordSpace(space)) => space
                .0
                .iter()
                .find(|(field, _)| field == step)
                .map(|(_, field)| field.clone()),
            Some(Value::SeqSpace(_)) => {
                let Key::Int(position) = step else {
                    return Err(Error::Bug("a sequence field without a position".to_owned()));
                };
                let length = allocate::sequence_path(&path[..depth].to_vec(), 0)?;
                let Some(leaf) = cx.model.layout.get(&length).cloned() else {
                    return Err(Error::Bug(
                        "a sequence layout without its length".to_owned(),
                    ));
                };
                let bits = leaf
                    .bits
                    .iter()
                    .map(|&bit| cx.manager.current(bit))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut short = Vec::new();
                for (code, key) in leaf.choices.iter().flatten().enumerate() {
                    if matches!(key, Key::Int(length) if length < position) {
                        let code = u64::try_from(code)
                            .map_err(|_| Error::Bug("a length code beyond 2^64".to_owned()))?;
                        short.push(cx.manager.encoding(&bits, code)?);
                    }
                }
                return cx.manager.any(&short).map(Some);
            }
            _ => return Ok(None),
        };
    }
    Ok(None)
}

/// The bits of a scalar field whose code `i` stands for `keys[i]`,
/// re-encoded so that each key gets its code in `alternatives`.
fn recode(
    cx: &mut Cx<'_>,
    bits: &[Bdd],
    keys: &[Key],
    alternatives: &[Key],
) -> Result<Vec<Bdd>, Error> {
    let mut positions = std::collections::HashMap::new();
    for (index, key) in alternatives.iter().enumerate() {
        positions.insert(key, index);
    }
    let mut values = Vec::with_capacity(keys.len());
    for code in 0..keys.len() {
        cx.manager.check()?;
        let code = u64::try_from(code)
            .map_err(|_| Error::Bug("a scalar alphabet beyond 64-bit codes".to_owned()))?;
        values.push(cx.manager.encoding(bits, code)?);
    }
    let mut recoded = Vec::with_capacity(bits.len());
    for bit in 0..bits.len() {
        let mut terms = Vec::new();
        for (key, value) in keys.iter().zip(&values) {
            let position = positions.get(key).copied().unwrap_or(0);
            if u32::try_from(bit)
                .ok()
                .and_then(|shift| position.checked_shr(shift))
                .is_some_and(|rest| rest & 1 == 1)
            {
                terms.push(value);
            }
        }
        recoded.push(cx.manager.any(terms)?);
    }
    Ok(recoded)
}

/// `f` with the coordinates of `reverse` substituted: the action of the
/// inverse on a Boolean function of the state.
fn back(cx: &mut Cx<'_>, reverse: &Bits, f: &Bdd) -> Result<Bdd, Error> {
    if reverse.is_empty() {
        return Ok(f.clone());
    }
    let substitution: Vec<(Bit, Bdd)> = reverse
        .iter()
        .map(|(bit, value)| (*bit, value.clone()))
        .collect();
    cx.manager.compose(f, &substitution)
}

/// Whether the renaming keeps the set of `legal` states a step leaves the
/// layout from. The set is a union of terms, and so is its renaming, of the
/// renamed terms: the two are equal when each term of one lies within the
/// other. Mostly a renamed term is another term. A term is a pair, the
/// states where both hold, and is joined only where it is no other term.
fn same_escapes(cx: &mut Cx<'_>, reverse: &Bits, legal: &Bdd) -> Result<bool, Error> {
    let mut terms = Vec::new();
    let mut renamed = Vec::new();
    let mut guards: HashMap<Bdd, Bdd> = HashMap::new();
    for (guard, predicate) in cx.model.invalid_terms(cx.manager) {
        let guard = cx.manager.and(&guard, legal)?;
        let moved = match guards.get(&guard) {
            Some(moved) => moved.clone(),
            None => back(cx, reverse, &guard)?,
        };
        guards.insert(guard.clone(), moved.clone());
        renamed.push((moved, back(cx, reverse, &predicate)?));
        terms.push((guard, predicate));
    }
    Ok(within(cx, &renamed, &terms)? && within(cx, &terms, &renamed)?)
}

/// Whether the renaming keeps the `legal` states each invariant fails in. One
/// kept as its conjuncts fails where one of them does, and a renaming mostly
/// takes a conjunct to another, so the rest of them are compared first. Equal
/// rests are a proof. Different ones prove nothing, since another conjunct
/// can fail wherever they differ: all the conjuncts are then compared.
fn same_invariants(cx: &mut Cx<'_>, reverse: &Bits, legal: &Bdd) -> Result<bool, Error> {
    let apart = cx.model.conjuncts.clone();
    let whole = cx
        .model
        .properties
        .iter()
        .filter(|(name, _)| apart.iter().all(|(kept, _)| kept != name))
        .map(|(_, holds)| vec![holds.clone()]);
    let whole: Vec<_> = whole.collect();
    for conjuncts in apart.into_iter().map(|(_, holds)| holds).chain(whole) {
        let mut moved = Vec::with_capacity(conjuncts.len());
        for holds in &conjuncts {
            moved.push(back(cx, reverse, holds)?);
        }
        if !same_conjunction(cx, &conjuncts, &moved, legal)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two lists of conjuncts hold in the same `legal` states. Their
/// conjunctions can be far larger than any conjunct, so they are built only
/// where no search for a state in one and not in the other comes to an end.
fn same_conjunction(
    cx: &mut Cx<'_>,
    left: &[Bdd],
    right: &[Bdd],
    legal: &Bdd,
) -> Result<bool, Error> {
    let fails = failures(cx, left, legal)?;
    let others = failures(cx, right, legal)?;
    let lost = apart_from(cx, &fails, &others)?;
    let gained = apart_from(cx, &others, &fails)?;
    if lost == gained {
        return Ok(true);
    }
    let lost = meets(cx, &lost, right)?;
    if lost == Some(true) {
        return Ok(false);
    }
    match (lost, meets(cx, &gained, left)?) {
        (_, Some(true)) => Ok(false),
        (Some(false), Some(false)) => Ok(true),
        _ => Ok(cx.manager.any(&fails)? == cx.manager.any(&others)?),
    }
}

/// The `legal` states each of `conjuncts` fails in.
fn failures(cx: &mut Cx<'_>, conjuncts: &[Bdd], legal: &Bdd) -> Result<Vec<Bdd>, Error> {
    let mut fails = Vec::with_capacity(conjuncts.len());
    for holds in conjuncts {
        let outside = cx.manager.not(holds)?;
        fails.push(cx.manager.and(&outside, legal)?);
    }
    Ok(fails)
}

/// Whether every one of `conjuncts` holds in some state of `set`; `None` when
/// the search for one reads more than
/// [`Limits::meeting_nodes`](crate::Limits::meeting_nodes) nodes. It follows
/// one state bit after another through all the diagrams at once, and goes on
/// only where none is false.
fn meets(cx: &mut Cx<'_>, set: &Bdd, conjuncts: &[Bdd]) -> Result<Option<bool>, Error> {
    let mut all = vec![set.clone()];
    all.extend_from_slice(conjuncts);
    if all.iter().any(|one| cx.manager.is_false(one)) {
        return Ok(Some(false));
    }
    all.retain(|one| !cx.manager.is_true(one));
    let mut read = 0;
    let mut seen: HashSet<Vec<Bdd>> = HashSet::new();
    let mut open = vec![all];
    while let Some(all) = open.pop() {
        if all.is_empty() {
            return Ok(Some(true));
        }
        if seen.contains(&all) {
            continue;
        }
        cx.manager.check()?;
        read += all.len();
        if read > cx.limits.meeting_nodes {
            return Ok(None);
        }
        let mut nodes = Vec::with_capacity(all.len());
        for one in &all {
            let BddNode::Inner { var, low, high } = cx.manager.node(one)? else {
                return Err(Error::Bug("a constant diagram in a search".to_owned()));
            };
            nodes.push((var, low, high));
        }
        let Some(first) = nodes.iter().map(|(var, ..)| *var).min() else {
            continue;
        };
        for side in [false, true] {
            let mut next = Vec::with_capacity(all.len());
            let mut known = HashSet::new();
            let mut dead = false;
            for (one, (var, low, high)) in all.iter().zip(&nodes) {
                let taken = match (*var == first, side) {
                    (false, _) => one,
                    (true, false) => low,
                    (true, true) => high,
                };
                if cx.manager.is_false(taken) {
                    dead = true;
                    break;
                }
                if !cx.manager.is_true(taken) && known.insert(taken.clone()) {
                    next.push(taken.clone());
                }
            }
            if !dead {
                open.push(next);
            }
        }
        seen.insert(all);
    }
    Ok(Some(false))
}

/// The union of the `sets` that are not among `others`.
fn apart_from(cx: &mut Cx<'_>, sets: &[Bdd], others: &[Bdd]) -> Result<Bdd, Error> {
    let others: HashSet<&Bdd> = others.iter().collect();
    cx.manager
        .any(sets.iter().filter(|set| !others.contains(set)))
}

/// Whether each of `parts` lies within the union of `whole`, which is not
/// built. A pair stands for the states where both of it hold.
fn within(cx: &mut Cx<'_>, parts: &[(Bdd, Bdd)], whole: &[(Bdd, Bdd)]) -> Result<bool, Error> {
    let known: HashSet<&(Bdd, Bdd)> = whole.iter().collect();
    for part in parts.iter().filter(|part| !known.contains(part)) {
        let mut rest = cx.manager.and(&part.0, &part.1)?;
        for (guard, predicate) in whole {
            if cx.manager.is_false(&rest) {
                break;
            }
            let covered = cx.manager.and(&rest, guard)?;
            let covered = cx.manager.and(&covered, predicate)?;
            if !cx.manager.is_false(&covered) {
                let outside = cx.manager.not(&covered)?;
                rest = cx.manager.and(&rest, &outside)?;
            }
        }
        if !cx.manager.is_false(&rest) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The states of `legal` on which no recorded operator fails. The relation
/// has no meaning on the others, and a search ends at the first of them it
/// reaches, so each operator must fail on whole orbits.
fn defined_states(cx: &mut Cx<'_>, reverse: &Bits, legal: &Bdd) -> Result<Bdd, Error> {
    let failing: Vec<Bdd> = [
        &cx.model.invariant_partials,
        &cx.model.constraint_partials,
        &cx.model.action_partials,
    ]
    .into_iter()
    .chain(&cx.model.unviewed_partials)
    .flat_map(OrderedMap::values)
    .cloned()
    .collect();
    let mut defined = legal.clone();
    for states in failing {
        let states = cx.manager.and(&states, legal)?;
        require(
            back(cx, reverse, &states)? == states,
            "asymmetric states where an operator fails",
        )?;
        let rest = cx.manager.not(&states)?;
        defined = cx.manager.and(&defined, &rest)?;
    }
    Ok(defined)
}

/// Refuses a generator that does not preserve `Init`, the constraint, an
/// invariant, the states that break a property or, for each effect, the number of witnesses enabled in each
/// state. The renamed update is `P o Update o P^-1`.
///
/// `Init`, the constraint, the invariants, the witnesses' guards and their
/// effects are compared on the legal states, where no field holds a padding
/// code: no search reaches the
/// others, and a reading there, such as `f[x]` for a padding code of `x`,
/// need not be symmetric. The generator must map the legal states onto
/// themselves, so the comparison covers every state it can move. The
/// states a step leaves the layout from are compared as one set.
fn verify_generator(cx: &mut Cx<'_>, forward: &Bits, reverse: &Bits) -> Result<(), Error> {
    let legal = infer::layout_domain(cx)?;
    require(
        back(cx, reverse, &legal)? == legal,
        "a symmetry generator that moves a padding code",
    )?;
    let inferred = cx.dialect.as_any().is::<InferredPathDialect>();
    // A step that leaves the layout is refused only where the search reaches
    // its source, so one state of an orbit has to answer for all.
    if (inferred || cx.model.defer_escapes) && cx.model.has_invalid(cx.manager) {
        require(
            same_escapes(cx, reverse, &legal)?,
            "asymmetric assignment outside finite layout",
        )?;
    }
    let legal = defined_states(cx, reverse, &legal)?;
    let preserved = [cx.model.initial.clone(), cx.model.constraint.clone()];
    let mut symmetric = same_invariants(cx, reverse, &legal)?;
    for predicate in &preserved {
        let renamed = back(cx, reverse, predicate)?;
        let renamed = cx.manager.and(&renamed, &legal)?;
        if renamed != cx.manager.and(predicate, &legal)? {
            symmetric = false;
            break;
        }
    }
    require(symmetric, "asymmetric Init, constraint or invariant")?;
    for states in cx.model.property_states(cx.manager)? {
        let renamed = back(cx, reverse, &states)?;
        let renamed = cx.manager.and(&renamed, &legal)?;
        require(
            renamed == cx.manager.and(&states, &legal)?,
            ASYMMETRIC_PROPERTY,
        )?;
    }

    let Some(witnesses) = cx.model.witnesses.clone() else {
        return Err(Error::Bug(
            "a permuted model without its action witnesses".to_owned(),
        ));
    };
    let variables: Vec<Bit> = cx.model.variables().collect();
    let mut after = Witnesses::new();
    for (update, guards) in witnesses.iter() {
        let change: Bits = update.iter().cloned().collect();
        let changed: HashSet<Var> = change.keys().map(|bit| bit.current()).collect();
        let substitution: Vec<(Bit, Bdd)> = update.iter().cloned().collect();
        let mut conjugate = Bits::new();
        for &name in &variables {
            cx.manager.check()?;
            let value = match forward.get(&name) {
                None => match change.get(&name) {
                    None => continue,
                    Some(next) => back(cx, reverse, next)?,
                },
                Some(coordinate) => {
                    let support = cx.manager.support(coordinate)?;
                    if !support.iter().any(|var| changed.contains(var)) {
                        continue;
                    }
                    let applied = cx.manager.compose(coordinate, &substitution)?;
                    back(cx, reverse, &applied)?
                }
            };
            if value != cx.manager.current(name)? {
                conjugate.insert(name, value);
            }
        }
        let effect = legal_effect(cx, &legal, &conjugate)?;
        for (guard, copies) in guards {
            let guard = back(cx, reverse, guard)?;
            let guard = cx.manager.and(&guard, &legal)?;
            if !cx.manager.is_false(&guard) {
                partition::add_witnesses(&mut after, &effect, guard, *copies);
            }
        }
    }
    // The witnesses are compared on the legal states too: a guard such as
    // `f[x] < 2` reads `f` at a padding code of `x` outside them.
    let mut before = Witnesses::new();
    for (update, guards) in witnesses.iter() {
        let change: Bits = update.iter().cloned().collect();
        let effect = legal_effect(cx, &legal, &change)?;
        for (guard, copies) in guards {
            let guard = cx.manager.and(guard, &legal)?;
            if !cx.manager.is_false(&guard) {
                partition::add_witnesses(&mut before, &effect, guard, *copies);
            }
        }
    }
    require(
        same_witnesses(cx, &after, &before)?,
        "asymmetric action witnesses",
    )
}

/// Whether each effect has the same number of enabled witnesses in every
/// state on both sides. A renaming mostly takes one guard to another, so the
/// guards both sides have are left out first. Only the rest are counted state
/// by state, which can need a diagram far larger than the guards.
///
/// An effect is a function of every state, and its value where the action is
/// not enabled means nothing. Effects that differ there only are found last,
/// among the witnesses that are left ([`same_under_guards`]).
fn same_witnesses(cx: &mut Cx<'_>, after: &Witnesses, before: &Witnesses) -> Result<bool, Error> {
    let none = OrderedMap::new();
    let lost = before.keys().filter(|effect| !after.contains_key(effect));
    let (mut left, mut right) = (Vec::new(), Vec::new());
    for effect in after.keys().chain(lost) {
        let renamed = after.get(effect).unwrap_or(&none);
        let own = before.get(effect).unwrap_or(&none);
        if extra_layers(cx, renamed, own)? != extra_layers(cx, own, renamed)? {
            left.extend(beyond(effect, renamed, own));
            right.extend(beyond(effect, own, renamed));
        }
    }
    same_under_guards(cx, &left, right)
}

/// A witness of an action: its effect, its guard and how many share both.
type Witness = (Effect, Bdd, u64);

/// The witnesses with `effect` that `guards` has beyond `others`.
fn beyond(
    effect: &Effect,
    guards: &OrderedMap<Bdd, u64>,
    others: &OrderedMap<Bdd, u64>,
) -> Vec<Witness> {
    guards
        .iter()
        .filter_map(|(guard, copies)| {
            let extra = copies.saturating_sub(others.get(guard).copied().unwrap_or(0));
            (extra > 0).then(|| (effect.clone(), guard.clone(), extra))
        })
        .collect()
}

/// Whether each of `left` has a partner of its own in `right` with the same
/// guard and, in the states of the guard, the same effect. That is an
/// equivalence, so any order of pairing gives the same answer. `false` proves
/// no asymmetry: the guards of one side can be split in another way.
fn same_under_guards(
    cx: &mut Cx<'_>,
    left: &[Witness],
    mut right: Vec<Witness>,
) -> Result<bool, Error> {
    for (effect, guard, copies) in left {
        let mut open = *copies;
        for (other, enabled, rest) in &mut right {
            if open == 0 {
                break;
            }
            if *rest == 0 || enabled != guard || !agree(cx, guard, effect, other)? {
                continue;
            }
            let paired = open.min(*rest);
            open -= paired;
            *rest -= paired;
        }
        if open > 0 {
            return Ok(false);
        }
    }
    Ok(right.iter().all(|(_, _, rest)| *rest == 0))
}

/// Whether two effects lead from every state of `guard` to the same state. A
/// bit that an effect leaves out keeps its value.
fn agree(cx: &mut Cx<'_>, guard: &Bdd, left: &Effect, right: &Effect) -> Result<bool, Error> {
    let bits: HashSet<Bit> = left
        .iter()
        .chain(right.iter())
        .map(|(bit, _)| *bit)
        .collect();
    for bit in bits {
        cx.manager.check()?;
        let current = cx.manager.current(bit)?;
        let value = |effect: &Effect| {
            effect
                .iter()
                .find(|(changed, _)| *changed == bit)
                .map_or_else(|| current.clone(), |(_, value)| value.clone())
        };
        let (left, right) = (value(left), value(right));
        if left == right {
            continue;
        }
        let left = cx.manager.and(guard, &left)?;
        if left != cx.manager.and(guard, &right)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The [`witness_layers`] of the witnesses `guards` has beyond `others`.
fn extra_layers(
    cx: &mut Cx<'_>,
    guards: &OrderedMap<Bdd, u64>,
    others: &OrderedMap<Bdd, u64>,
) -> Result<Vec<(Bdd, u64)>, Error> {
    let mut layers = Vec::new();
    for (guard, copies) in guards {
        let extra = copies.saturating_sub(others.get(guard).copied().unwrap_or(0));
        witness_layers(cx, &mut layers, guard, extra)?;
    }
    Ok(layers)
}

/// The identity of `change` on the legal states: each bit keeps its value
/// elsewhere, and a bit no legal state changes is left out. An `EXCEPT` at a
/// state variable's index writes differently at its padding codes once
/// renamed.
fn legal_effect(cx: &mut Cx<'_>, legal: &Bdd, change: &Bits) -> Result<Effect, Error> {
    let mut restricted = Bits::new();
    for (bit, value) in change {
        cx.manager.check()?;
        let current = cx.manager.current(*bit)?;
        let value = cx.manager.ite(legal, value, &current)?;
        if value != current {
            restricted.insert(*bit, value);
        }
    }
    Ok(partition::effect(&restricted))
}

/// Adds `multiplicity` witnesses enabled on `guard` to one effect's
/// `layers`, where layer `k` holds the states with more than `k` enabled
/// witnesses. Unlike the witnesses themselves, which [`partition::merge`]
/// groups by first fit, the layers do not depend on their order.
fn witness_layers(
    cx: &mut Cx<'_>,
    layers: &mut Vec<(Bdd, u64)>,
    guard: &Bdd,
    multiplicity: u64,
) -> Result<(), Error> {
    if multiplicity == 0 {
        return Ok(());
    }
    // Layer `n` becomes itself with the states of `guard` in layer
    // `n - multiplicity`; every state is in a layer below the first. So it
    // is constant between the ends of the old runs, and those moved up.
    let mut ends = Vec::with_capacity(layers.len());
    let mut end = 0_u64;
    for (_, run) in layers.iter() {
        end = end.saturating_add(*run);
        ends.push(end);
    }
    let mut cuts: Vec<u64> = ends
        .iter()
        .flat_map(|&end| [end, end.saturating_add(multiplicity)])
        .chain([multiplicity])
        .collect();
    cuts.sort_unstable();
    cuts.dedup();
    let old = std::mem::take(layers);
    let layer = |number: u64| {
        let run = ends.partition_point(|&end| end < number);
        old.get(run).map(|(states, _)| states)
    };
    let mut below = 0;
    for cut in cuts {
        cx.manager.check()?;
        let moved = if cut <= multiplicity {
            Some(guard.clone())
        } else {
            match layer(cut - multiplicity) {
                Some(states) => Some(cx.manager.and(guard, states)?),
                None => None,
            }
        };
        let states = match (layer(cut), moved) {
            (Some(kept), Some(moved)) => cx.manager.or(kept, &moved)?,
            (Some(kept), None) => kept.clone(),
            (None, Some(moved)) => moved,
            (None, None) => break,
        };
        if cx.manager.is_false(&states) {
            break;
        }
        match layers.last_mut() {
            Some((last, run)) if *last == states => *run += cut - below,
            _ => layers.push((states, cut - below)),
        }
        below = cut;
    }
    Ok(())
}

/// The fixed-coordinate equations of every group element of a permuted
/// model, for the replay fixture: one list per element in sorted order,
/// one equation `bit == image` per renamed coordinate. `None` for another
/// dialect.
///
/// # Errors
///
/// A stop.
pub fn count_equations(cx: &mut Cx<'_>) -> Result<Option<Vec<Vec<Bdd>>>, Error> {
    let Some(permuted) = Permuted::of(cx.dialect) else {
        return Ok(None);
    };
    let permutations = permuted.permutations.clone();
    let mut equations = Vec::with_capacity(permutations.len());
    for rename in permutations.values() {
        let mut terms = Vec::with_capacity(rename.len());
        for (bit, value) in rename.iter() {
            let current = cx.manager.current(*bit)?;
            terms.push(cx.manager.equiv(&current, value)?);
        }
        equations.push(terms);
    }
    Ok(Some(equations))
}
