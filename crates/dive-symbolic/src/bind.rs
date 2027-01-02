//! Binding a document to a model.
//!
//! This file is complete. [`source_model`] is `SourceModel.__init__` of
//! `scripts/symbolic/engine.py` step for step, in its refusal order, and
//! [`step`] is `bind_source_model`. Every step calls the function of the
//! slice that ports it:
//!
//! | Step | Function | Stage | Slice |
//! |---|---|---|---|
//! | constants, overrides | [`dialect::constant`], [`ops::literal`] | `constants` | K1 |
//! | `ASSUME`s | [`eval::eval`], [`dialect::boolean`] | `assume[i]` | K2 |
//! | `SPECIFICATION` | [`spec::check_specification`] | `spec` | K2 |
//! | layout bounds | [`dialect::layout_types`] | `layout.types` | K3 |
//! | set-domain narrowing | [`refine::narrow`] | | E7 |
//! | allocation | [`allocate::allocate`] | `layout.leaves[i]`, `variables[i]` | K3 |
//! | `Init` | [`dialect::build_initial`] | `init` | K4 |
//! | constraint, invariants | [`eval::eval`], [`Manager::conjunction`] | `constraint`, `property[i]` | K4, F3 |
//! | action witnesses | [`dialect::branches`], [`dialect::encode`] | `witness[i]` | K4 |
//! | equivariance | [`symmetry::index::check_equivariance`] | | K5 |
//! | merge | [`partition::merge`] | `effects[i]`, `partitions[i]` | K5 |
//!
//! A model class that specializes the source model (value-permutation
//! symmetry, property proof, named induction, symbolic path, orbit proof)
//! binds through [`source_model`] with its own dialect.

use std::collections::BTreeSet;

use crate::allocate::{self, Plan, TableOrder};
use crate::bdd::{Bdd, Manager};
use crate::branches;
use crate::conjuncts;
use crate::dialect::{self, Base, Dialect};
use crate::encode;
use crate::error::{Coord, Error, require, require_index_permutation};
use crate::eval;
use crate::input::{InputFormat, SymbolicInput, Symmetry, VIEW_OBLIGATION};
use crate::limits::Limits;
use crate::model::{Assigned, Bits, Bound, Cx, Deferred, Env, Model, OrderedPartial};
use crate::ops;
use crate::partition::{self, Update};
use crate::property::infer;
use crate::refine;
use crate::spec;
use crate::step_box;
use crate::symmetry::{self, permuted::Permuted};
use crate::whole;
use dive_ir::ExprId;

/// State bits a layout may use for a search.
pub const SEARCH_BIT_LIMIT: u32 = 512;

/// State bits a layout may use for direct induction, which stores no
/// layers, counts nothing and transfers no predicate.
pub const DIRECT_INDUCTION_BIT_LIMIT: u32 = 2048;

/// The most witnesses the enumeration of `Next` may expand.
pub const WITNESS_LIMIT: u64 = 100_000;

/// Asked when the declared layout is allocated and has a field of more than
/// [`FIELD_LIMIT`](infer::FIELD_LIMIT) alternatives: whether the check was
/// answered without it ([`Ahead`](crate::Ahead)).
pub type Answered<'a> = &'a dyn Fn() -> bool;

/// What to bind.
#[derive(Clone, Copy, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent switches of one bind, each named by its caller"
)]
pub struct Request<'a> {
    /// The document.
    pub input: &'a SymbolicInput,
    /// The configured invariant that declares the finite layout; none when
    /// the dialect infers the layout.
    pub type_invariant: Option<&'a str>,
    /// Ablation: allocate each variable whole, in declaration order.
    pub order_by_path: bool,
    /// Ablation: compute each action image in one operation.
    pub single_partition: bool,
    /// The members wide set fields are narrowed to, under refinement.
    pub learned: Option<&'a [Coord]>,
    /// Whether the model is bound for direct induction.
    pub direct_induction: bool,
    /// Whether an action's assignment outside the layout is recorded as an
    /// invalid source instead of refused, for a checker that refuses only
    /// a reached one ([`search::first_violation`](crate::search::first_violation)).
    /// Ignored under symmetry, whose proofs read the effects as exact.
    pub defer_escapes: bool,
}

/// Whether `declaration` is the full permutation group of two to six model
/// values: the identity and its maps are every permutation of the indices.
fn full_group(declaration: &Symmetry) -> bool {
    let size = declaration.atoms.len();
    if !(2..=6).contains(&size) {
        return false;
    }
    let identity: Vec<usize> = (0..size).collect();
    let mut group = BTreeSet::from([identity.as_slice()]);
    for map in &declaration.maps {
        let mut sorted = map.clone();
        sorted.sort_unstable();
        if sorted != identity {
            return false;
        }
        group.insert(map.as_slice());
    }
    group.len() == (1..=size).product::<usize>()
}

/// The pipeline of `SourceModel.__init__` on a fresh model.
#[allow(
    clippy::too_many_lines,
    reason = "one constructor, step for step with SourceModel.__init__"
)]
fn construct(
    cx: &mut Cx<'_>,
    request: &Request<'_>,
    plan: Plan,
    answered: Option<Answered<'_>>,
) -> Result<(), Error> {
    let doc = request.input;
    if doc.symmetry.is_some() {
        doc.require_unconstrained_actions()?;
    }
    let env = Env::default();
    let unassigned = Assigned::new();

    for constant in &doc.constants {
        let value = dialect::constant(cx, constant)?;
        cx.model.constants.push(value);
    }
    // The document's overrides are a JSON object keyed by decimal
    // definition id; Python reads them in the order of those strings.
    let mut overrides: Vec<_> = doc
        .overrides
        .iter()
        .map(|(def, value)| (def.0.to_string(), *def, value))
        .collect();
    overrides.sort_by(|left, right| left.0.cmp(&right.0));
    for (_, def, value) in overrides {
        let value = ops::literal(cx, value)?;
        cx.model.overrides.insert(def, value);
    }
    // A set read before every constant had its value is read again.
    cx.model.constant_defs.clear();
    cx.model.constant_sets.clear();
    let names: BTreeSet<&str> = cx.model.names.iter().map(String::as_str).collect();
    require(
        names.len() == cx.model.names.len(),
        "ambiguous state variable names",
    )?;

    cx.model.reading_init = true;
    for (index, assumption) in doc.assumptions.iter().enumerate() {
        // Only ground operators this engine implements can discharge an
        // assumption. A false or unevaluable premise never yields Holds.
        let value = eval::eval(cx, assumption.expr, &env, &unassigned)?;
        let holds = dialect::boolean(cx, &value)?;
        let label = if assumption.name.is_empty() {
            (index + 1).to_string()
        } else {
            assumption.name.clone()
        };
        if !cx.manager.is_true(&holds) {
            let reason = format!("ASSUME {label} did not evaluate to TRUE");
            return Err(if cx.manager.is_false(&holds) {
                Error::FalseAssumption { index, reason }
            } else {
                Error::refusal(reason)
            });
        }
    }

    if let Some(name) = &doc.specification {
        spec::check_specification(cx, name)?;
    }

    let mut types = dialect::layout_types(cx, request.type_invariant)?;
    let mut atoms: &[String] = &[];
    cx.model.symmetry = doc.symmetry.is_some();
    if let Some(declaration) = &doc.symmetry {
        atoms = &declaration.atoms;
        require_index_permutation(
            full_group(declaration),
            "expected a full finite permutation group",
        )?;
    }
    cx.model.refining = request.learned.is_some();
    cx.model.defer_escapes = request.defer_escapes && !cx.model.symmetry;
    for invariant in &doc.invariants {
        cx.model.record_layout |= whole::whole_record_layout(doc, invariant.expr)?;
    }
    if let Some(learned) = request.learned {
        refine::narrow(cx, &mut types, learned)?;
    }
    cx.model.types = types.clone();
    allocate::allocate(cx, &types, atoms, &plan)?;
    if let Some(answered) = answered
        && cx.model.layout.values().any(|leaf| {
            leaf.choices
                .as_ref()
                .is_some_and(|choices| choices.len() > infer::FIELD_LIMIT)
        })
        && answered()
    {
        return Err(Error::Answered);
    }

    // TLC counts every enabled Init witness before symmetry or duplicate
    // elimination. The search keeps their union; induction checks it.
    // If no witness holds, the union is empty. Keep binding the model
    // so the same layout checks and proof obligations apply.
    dialect::build_initial(cx, doc.init)?;
    if !cx.model.initial_missing.is_empty() {
        return Err(Error::Grow(cx.model.initial_missing.clone()));
    }
    cx.model.reading_init = false;

    // A refusal while the formulas are read names a recorded partial
    // operator that Init already meets instead: Core's evaluation error.
    let updates = match formulas(cx, doc, plan.conjuncts, &env, &unassigned) {
        Err(Error::Refusal(reason)) => {
            let initial = cx.model.initial.clone();
            let admitted = cx.manager.and(&initial, &cx.model.constraint)?;
            cx.model.check_partials(cx.manager, &initial, &admitted)?;
            return Err(Error::Refusal(reason));
        }
        read => read?,
    };
    cx.model.deferring = None;
    if cx.model.symmetry {
        symmetry::index::check_equivariance(cx, &updates)?;
    }
    // Disjoint witnesses with the same effect share an image and keep the
    // exact generated multiplicity on every concrete source.
    partition::merge(cx, updates)?;
    cx.model.single_partition = request.single_partition;
    Ok(())
}

/// Reads the constraints, the invariants, then `Next`, recording the
/// partial operators of a deferring dialect: the constraint, property and
/// witness stages of [`construct`]. Returns the guarded updates.
fn formulas(
    cx: &mut Cx<'_>,
    doc: &SymbolicInput,
    apart: bool,
    env: &Env,
    unassigned: &Assigned,
) -> Result<Vec<Update>, Error> {
    // TLC reads the constraints of every state it reaches, before its
    // invariants: their partial operators are recorded with the
    // invariants', ahead of them, and checked against the same states.
    let defers = cx.dialect.defers_partials();
    cx.model.deferring = defers.then_some(Deferred::Invariants);
    let mut remaining = cx.manager.constant(true);
    for &constraint in &doc.constraints {
        if cx.manager.is_false(&remaining) {
            break;
        }
        // TLC stops at the first constraint a state fails.
        let holds = ops::narrowed(cx, &remaining, |cx| {
            let value = eval::eval(cx, constraint, env, unassigned)?;
            dialect::boolean(cx, &value)
        })?;
        remaining = cx.manager.and(&remaining, &holds)?;
    }
    cx.model.constraint = remaining;
    cx.model.constraint_partials = cx.model.invariant_partials.clone();
    invariants(cx, doc, apart, env, unassigned)?;
    for property in &doc.init_properties {
        let value = eval::eval(cx, property.expr, env, unassigned)?;
        let predicate = dialect::boolean(cx, &value)?;
        cx.model
            .init_properties
            .push((property.name.clone(), predicate));
    }

    cx.model.deferring = defers.then_some(Deferred::Actions);
    let mut updates: Vec<Update> = Vec::new();
    let mut excluded: Vec<Update> = Vec::new();
    let mut expanded = 0_u64;
    let mut broken = step_box::Found::new();
    let properties = doc.step_properties.as_deref().unwrap_or_default();
    let next = branches::Call {
        expr: doc.next,
        env,
        init: false,
        guard: cx.manager.constant(true),
        assigned: unassigned,
        action_conjunct: false,
    };
    let mut read = |cx: &mut Cx<'_>, guard: Bdd, assigned: &Assigned| {
        let copies = cx.model.multiplicity.unwrap_or(1);
        expanded = expanded.saturating_add(copies);
        require(
            expanded <= WITNESS_LIMIT,
            "transition exceeds 100000 expanded action witnesses",
        )?;
        if cx.model.deferring.is_some() && assigned.len() < cx.model.names.len() {
            // TLC reports the step where a reached state takes it. Until then
            // it has no successor to add.
            return ops::reached(cx, &guard, encode::INCOMPLETE);
        }
        let bits = dialect::encode(cx, assigned, Some(&guard))?;
        let mut change = Bits::new();
        for (bit, value) in bits.iter() {
            if *value != cx.manager.current(*bit)? {
                change.insert(*bit, value.clone());
            }
        }
        if !properties.is_empty() {
            let effect = partition::effect(&change);
            step_box::read(cx, properties, env, assigned, &guard, &effect, &mut broken)?;
        }
        let (guard, rejected) =
            permitted(cx, &doc.action_constraints, env, assigned, &change, guard)?;
        if rejected != cx.manager.constant(false) {
            excluded.push(Update {
                guard: rejected,
                change: change.clone(),
                copies,
            });
        }
        if guard != cx.manager.constant(false) {
            updates.push(Update {
                guard,
                change,
                copies,
            });
        }
        Ok(())
    };
    branches::counted(cx, Some(1), |cx| dialect::branches(cx, &next, &mut read))?;
    partition::exclude(cx, excluded);
    cx.model.step_violations = broken
        .iter()
        .map(|((property, effect), guard)| step_box::Violating {
            property: *property,
            guard: guard.clone(),
            effect: effect.clone(),
        })
        .collect();
    Ok(updates)
}

/// Reads the invariants into [`Model::properties`]: the large ones as groups
/// of their conjuncts when `apart` allows it ([`Plan::conjuncts`]).
fn invariants(
    cx: &mut Cx<'_>,
    doc: &SymbolicInput,
    apart: bool,
    env: &Env,
    unassigned: &Assigned,
) -> Result<(), Error> {
    for invariant in &doc.invariants {
        let view = invariant.name == VIEW_OBLIGATION;
        if view {
            cx.model.unviewed_partials = Some(cx.model.invariant_partials.clone());
        } else if apart
            && doc.symmetry.is_none()
            && let Some(parts) = conjuncts::read(cx, invariant.expr, env, unassigned)?
            // A renaming can take a conjunct to a later one, and so a state
            // where the first fails to one where TLC never reads it.
            && (!Permuted::permutes(cx.dialect)
                || parts.steps.iter().all(|step| step.fails.is_empty()))
        {
            if parts.steps.len() > 1 && Permuted::permutes(cx.dialect) {
                let name = invariant.name.clone();
                cx.model.conjuncts.push((name, parts.conjuncts));
            }
            for step in parts.steps {
                for (reason, bad) in step.fails {
                    cx.model.ordered_partials.push(OrderedPartial {
                        after: cx.model.properties.len(),
                        reason,
                        bad,
                    });
                }
                let name = invariant.name.clone();
                cx.model.properties.push((name, step.holds));
            }
            continue;
        }
        let value = eval::eval(cx, invariant.expr, env, unassigned)?;
        let mut predicate = dialect::boolean(cx, &value)?;
        if view {
            // A state a constraint excludes has no view to fail.
            let excluded = cx.manager.not(&cx.model.constraint)?;
            predicate = cx.manager.or(&predicate, &excluded)?;
        }
        cx.model
            .properties
            .push((invariant.name.clone(), predicate));
    }
    Ok(())
}

/// Splits the steps of `guard` into those every `ACTION_CONSTRAINT`
/// permits and those one rejects. A step is a state with the successor
/// `assigned` gives it, so each is a set of current states.
fn permitted(
    cx: &mut Cx<'_>,
    constraints: &[ExprId],
    env: &Env,
    assigned: &Assigned,
    change: &Bits,
    guard: Bdd,
) -> Result<(Bdd, Bdd), Error> {
    if constraints.is_empty() {
        return Ok((guard, cx.manager.constant(false)));
    }
    // TLC tests the state constraint on the successor first. Keep a
    // state it excludes on the ordinary path: its invariants still need
    // checking, but its action constraints cannot fail.
    let eligible = if cx.manager.is_true(&cx.model.constraint) {
        guard.clone()
    } else {
        let inside = cx
            .manager
            .compose(&cx.model.constraint, &partition::effect(change))?;
        cx.manager.and(&guard, &inside)?
    };
    let mut remaining = eligible.clone();
    for &constraint in constraints {
        if cx.manager.is_false(&remaining) {
            break;
        }
        // Record a partial operator only on steps that reach this
        // constraint, including every preceding constraint's test.
        let holds = ops::narrowed(cx, &remaining, |cx| {
            let value = eval::eval(cx, constraint, env, assigned)?;
            dialect::boolean(cx, &value)
        })?;
        remaining = cx.manager.and(&remaining, &holds)?;
    }
    let fails = cx.manager.not(&remaining)?;
    let rejected = cx.manager.and(&eligible, &fails)?;
    let kept = cx.manager.not(&rejected)?;
    Ok((cx.manager.and(&guard, &kept)?, rejected))
}

/// Binds `request` with `dialect`: the pipeline of `SourceModel.__init__`.
///
/// # Errors
///
/// A refusal of the model, a stop, or [`Error::Grow`] under refinement.
pub fn source_model(
    manager: &mut Manager,
    request: &Request<'_>,
    dialect: Box<dyn Dialect>,
    plan: &Plan,
    limits: &Limits,
) -> Result<Bound, Error> {
    let model = build_model(manager, request, &*dialect, *plan, limits, None)?;
    Ok(Bound { model, dialect })
}

/// Borrow the dialect so a caller can inspect its progress after a refusal.
pub(crate) fn build_model(
    manager: &mut Manager,
    request: &Request<'_>,
    dialect: &dyn Dialect,
    plan: Plan,
    limits: &Limits,
    answered: Option<Answered<'_>>,
) -> Result<Model, Error> {
    let doc = request.input;
    require(
        doc.format == InputFormat::Safety,
        "incompatible bound IR exporter",
    )?;
    let mut model = Model::new(doc.clone(), manager);
    let mut cx = Cx::new(&doc.ir, manager, &mut model, dialect, limits);
    construct(&mut cx, request, plan, answered)?;
    Ok(model)
}

/// Binds `request` as a source model, and again under value-permutation
/// symmetry when swapping index bits cannot represent the configured group.
///
/// # Errors
///
/// A refusal of the model, a stop, or [`Error::Grow`] under refinement.
pub fn step(manager: &mut Manager, request: &Request<'_>, limits: &Limits) -> Result<Bound, Error> {
    step_unless(manager, request, limits, None)
}

/// [`step`], given up with [`Error::Answered`] once `answered` says so.
pub(crate) fn step_unless(
    manager: &mut Manager,
    request: &Request<'_>,
    limits: &Limits,
    answered: Option<Answered<'_>>,
) -> Result<Bound, Error> {
    // Direct induction never stores breadth-first layers, counts the graph,
    // transfers a positional predicate or reconstructs a word. Those paths,
    // and refined or compound symmetry, keep the search bound.
    let direct = request.direct_induction && request.learned.is_none();
    let plan = Plan {
        order_by_path: request.order_by_path,
        table_order: Some(if request.direct_induction {
            TableOrder::Outer
        } else {
            TableOrder::Inner
        }),
        state_bit_limit: if direct {
            DIRECT_INDUCTION_BIT_LIMIT
        } else {
            SEARCH_BIT_LIMIT
        },
        conjuncts: false,
    };
    match build_model(manager, request, &Base, plan, limits, answered) {
        Err(Error::NeedsValuePermutation(_)) => {
            let plan = (SEARCH_BIT_LIMIT, false);
            symmetry::permuted::bind_capped(manager, request, limits, plan, answered)
        }
        model => Ok(Bound {
            model: model?,
            dialect: Box::new(Base),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::full_group;
    use crate::input::Symmetry;

    fn symmetry(size: usize, maps: &[&[usize]]) -> Symmetry {
        Symmetry {
            atoms: (0..size).map(|index| format!("a{index}")).collect(),
            maps: maps.iter().map(|map| map.to_vec()).collect(),
        }
    }

    #[test]
    fn only_a_full_group_of_two_to_six_values_is_index_symmetry() {
        assert!(full_group(&symmetry(2, &[&[1, 0]])));
        assert!(full_group(&symmetry(
            3,
            &[&[0, 2, 1], &[1, 0, 2], &[1, 2, 0], &[2, 0, 1], &[2, 1, 0]]
        )));
        // The identity may be listed; a subgroup, a non-permutation and a
        // single value are not the full group.
        assert!(full_group(&symmetry(2, &[&[0, 1], &[1, 0]])));
        assert!(!full_group(&symmetry(3, &[&[1, 2, 0], &[2, 0, 1]])));
        assert!(!full_group(&symmetry(2, &[&[1, 1]])));
        assert!(!full_group(&symmetry(2, &[&[1, 0, 2]])));
        assert!(!full_group(&symmetry(1, &[])));
        assert!(!full_group(&symmetry(2, &[])));
    }
}
