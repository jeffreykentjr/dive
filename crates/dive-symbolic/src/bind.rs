//! Binding a document to a model.
//!
//! This file is complete. [`source_model`] is `SourceModel.__init__` of
//! `scripts/symbolic/engine.py` step for step, in its refusal order, and
//! [`step`] is `bind_source_model`. Every step calls the function of the
//! slice that ports it and, where the Python probe has a checkpoint, the
//! emitter of that stage, so a stage agrees with the oracle as soon as its
//! slice lands and no slice edits this file:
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
//! binds through [`source_model`] with its own dialect. The outermost binder
//! frames the bind for the probe, as [`step`] does: [`Probe::begin`] before
//! anything that can refuse, [`Probe::failed`] on an error, and [`bound`]
//! once its model is complete.

use std::collections::BTreeSet;
use std::sync::Arc;

use crate::allocate::{self, Plan, TableOrder};
use crate::bdd::{Bdd, Manager};
use crate::branches;
use crate::dialect::{self, Base, Dialect};
use crate::error::{Coord, Error, require, require_index_permutation};
use crate::eval;
use crate::input::{InputFormat, SymbolicInput, Symmetry};
use crate::limits::Limits;
use crate::model::{Assigned, Bits, Bound, Cx, Deferred, Env, Model};
use crate::ops;
use crate::partition;
use crate::probe::{self, Probe};
use crate::refine;
use crate::spec;
use crate::step_box;
use crate::symmetry;
use crate::whole;
use dive_ir::ExprId;

/// State bits a layout may use for a search.
pub const SEARCH_BIT_LIMIT: u32 = 512;

/// State bits a layout may use for direct induction, which stores no
/// layers, counts nothing and transfers no predicate.
pub const DIRECT_INDUCTION_BIT_LIMIT: u32 = 2048;

/// The most witnesses the enumeration of `Next` may expand.
pub const WITNESS_LIMIT: usize = 100_000;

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
fn construct(cx: &mut Cx<'_>, request: &Request<'_>, plan: Plan) -> Result<(), Error> {
    let doc = request.input;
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
    let names: BTreeSet<&str> = cx.model.names.iter().map(String::as_str).collect();
    require(
        names.len() == cx.model.names.len(),
        "ambiguous state variable names",
    )?;
    probe::bind::constants(cx)?;

    cx.model.reading_init = true;
    for (index, assumption) in doc.assumptions.iter().enumerate() {
        // Only ground operators this engine implements can discharge an
        // assumption. A false or unevaluable premise never yields Holds.
        cx.probe.stage("assume");
        let value = eval::eval(cx, assumption.expr, &env, &unassigned)?;
        probe::bind::assume(cx, &assumption.name, &value)?;
        let holds = dialect::boolean(cx, &value)?;
        let label = if assumption.name.is_empty() {
            (index + 1).to_string()
        } else {
            assumption.name.clone()
        };
        require(
            holds == cx.manager.constant(true),
            &format!("ASSUME {label} did not evaluate to TRUE"),
        )?;
    }

    cx.probe.stage("spec");
    if let Some(name) = &doc.specification {
        spec::check_specification(cx, name)?;
    }
    probe::bind::spec(cx, doc.specification.as_deref())?;

    cx.probe.stage("layout.types");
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
    probe::bind::layout_types(cx, &types, atoms)?;
    cx.probe.stage("layout.leaves");
    allocate::allocate(cx, &types, atoms, &plan)?;
    probe::bind::layout_leaves(cx)?;
    cx.probe.stage("variables");
    probe::bind::variables(cx)?;

    // TLC counts every enabled Init witness before symmetry or duplicate
    // elimination. The search keeps their union; induction checks it.
    cx.probe.stage("init");
    dialect::build_initial(cx, doc.init)?;
    probe::bind::init(cx)?;
    cx.probe.stage("constraint");
    require(cx.model.initial != cx.manager.constant(false), "empty Init")?;
    if !cx.model.initial_missing.is_empty() {
        return Err(Error::Grow(cx.model.initial_missing.clone()));
    }
    cx.model.reading_init = false;

    // A refusal while the formulas are read names a recorded partial
    // operator that Init already meets instead: Core's evaluation error.
    let updates = match formulas(cx, doc, &env, &unassigned) {
        Err(Error::Refusal(reason)) => {
            let initial = cx.model.initial.clone();
            let admitted = cx.manager.and(&initial, &cx.model.constraint)?;
            cx.model.check_partials(cx.manager, &initial, &admitted)?;
            return Err(Error::Refusal(reason));
        }
        read => read?,
    };
    cx.model.deferring = None;
    cx.probe.stage("effects");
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
    env: &Env,
    unassigned: &Assigned,
) -> Result<Vec<(Bdd, Bits)>, Error> {
    // TLC reads the constraints of every state it reaches, before its
    // invariants: their partial operators are recorded with the
    // invariants', ahead of them, and checked against the same states.
    let defers = cx.dialect.defers_partials();
    cx.model.deferring = defers.then_some(Deferred::Invariants);
    let mut terms = Vec::with_capacity(doc.constraints.len());
    for &constraint in &doc.constraints {
        let value = eval::eval(cx, constraint, env, unassigned)?;
        terms.push(dialect::boolean(cx, &value)?);
    }
    cx.model.constraint = cx.manager.conjunction(&terms)?;
    probe::bind::constraint(cx)?;
    cx.probe.stage("property");
    for invariant in &doc.invariants {
        let value = eval::eval(cx, invariant.expr, env, unassigned)?;
        let predicate = dialect::boolean(cx, &value)?;
        cx.model
            .properties
            .push((invariant.name.clone(), predicate));
    }
    probe::bind::properties(cx)?;

    cx.probe.stage("witness");
    cx.model.deferring = defers.then_some(Deferred::Actions);
    let mut updates: Vec<(Bdd, Bits)> = Vec::new();
    let mut excluded: Vec<(Bdd, Bits)> = Vec::new();
    let mut expanded = 0_usize;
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
    dialect::branches(cx, &next, &mut |cx, guard, assigned| {
        require(
            expanded < WITNESS_LIMIT,
            "transition exceeds 100000 expanded action witnesses",
        )?;
        expanded += 1;
        let bits = dialect::encode(cx, assigned, Some(&guard))?;
        let mut change = Bits::new();
        for (bit, value) in bits.iter() {
            if *value != cx.manager.current(*bit)? {
                change.insert(*bit, value.clone());
            }
        }
        probe::bind::witness(cx, &guard, assigned, &change)?;
        if !properties.is_empty() {
            let effect = partition::effect(&change);
            step_box::read(cx, properties, env, assigned, &guard, &effect, &mut broken)?;
        }
        let (guard, rejected) = permitted(cx, &doc.action_constraints, env, assigned, guard)?;
        if rejected != cx.manager.constant(false) {
            excluded.push((rejected, change.clone()));
        }
        if guard != cx.manager.constant(false) {
            updates.push((guard, change));
        }
        Ok(())
    })?;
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

/// Splits the steps of `guard` into those every `ACTION_CONSTRAINT`
/// permits and those one rejects. A step is a state with the successor
/// `assigned` gives it, so each is a set of current states.
fn permitted(
    cx: &mut Cx<'_>,
    constraints: &[ExprId],
    env: &Env,
    assigned: &Assigned,
    guard: Bdd,
) -> Result<(Bdd, Bdd), Error> {
    if constraints.is_empty() {
        let none = cx.manager.constant(false);
        return Ok((guard, none));
    }
    let mut terms = Vec::with_capacity(constraints.len());
    for &constraint in constraints {
        let value = eval::eval(cx, constraint, env, assigned)?;
        terms.push(dialect::boolean(cx, &value)?);
    }
    let holds = cx.manager.conjunction(&terms)?;
    let fails = cx.manager.not(&holds)?;
    Ok((
        cx.manager.and(&guard, &holds)?,
        cx.manager.and(&guard, &fails)?,
    ))
}

/// Binds `request` with `dialect`: the pipeline of `SourceModel.__init__`.
///
/// The caller frames the bind for the probe ([`step`] shows how); a model
/// class that adds steps of its own runs them on the returned model before
/// it calls [`bound`].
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
    probe: &mut dyn Probe,
) -> Result<Bound, Error> {
    let doc = request.input;
    require(
        doc.format == InputFormat::Safety,
        "incompatible bound IR exporter",
    )?;
    let mut model = Model::new(doc.clone(), manager);
    let mut cx = Cx::new(&doc.ir, manager, &mut model, &*dialect, limits, probe);
    construct(&mut cx, request, *plan)?;
    Ok(Bound { model, dialect })
}

/// Reports a complete bit-level model to the probe: the merged action list
/// and, except for named induction, its image relations. The stage in
/// progress is then the first one of the model class's check.
///
/// # Errors
///
/// A stop while the image relations are built, or an error while emitting the probe.
pub fn bound(
    manager: &mut Manager,
    bound: &mut Bound,
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<(), Error> {
    if !probe.enabled() {
        return Ok(());
    }
    let ir = Arc::clone(&bound.model.doc.ir);
    let kind = bound.dialect.kind();
    let mut cx = Cx::new(
        &ir,
        manager,
        &mut bound.model,
        &*bound.dialect,
        limits,
        probe,
    );
    cx.probe.stage("effects");
    probe::bind::effects(&mut cx)?;
    if kind != "induction" {
        cx.probe.stage("partitions");
        probe::bind::partitions(&mut cx)?;
    }
    cx.probe.stage(match kind {
        "property" => "support",
        "induction" => "result",
        _ => "layer",
    });
    Ok(())
}

/// Binds `request` as a source model, and again under value-permutation
/// symmetry when swapping index bits cannot represent the configured group.
///
/// # Errors
///
/// A refusal of the model, a stop, or [`Error::Grow`] under refinement.
pub fn step(
    manager: &mut Manager,
    request: &Request<'_>,
    limits: &Limits,
    probe: &mut dyn Probe,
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
    };
    probe.begin("source");
    let result = source_model(manager, request, Box::new(Base), &plan, limits, probe).and_then(
        |mut model| {
            bound(manager, &mut model, limits, probe)?;
            Ok(model)
        },
    );
    match result {
        Err(error) => {
            probe.failed(&error);
            match error {
                Error::NeedsValuePermutation(_) => {
                    symmetry::permuted::bind(manager, request, limits, probe)
                }
                error => Err(error),
            }
        }
        model => model,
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
