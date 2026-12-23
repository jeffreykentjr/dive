//! The `property` dialect.
//!
//! A property proof binds one configured invariant over the labeled
//! relation and widens the fragment of the source model:
//!
//! | Python override | What it adds |
//! |---|---|
//! | `layout_expression` | the layout is a top-level operator of the specification, not a configured invariant |
//! | `layout_types` | `TypeInvariant` by default; an inferred layout ([`infer`]) when there is none |
//! | `layout_escape` | an action leaving an inferred layout is recorded for the next trial, not refused |
//! | `complete_layout` | a variable the layout leaves out is a projected integer counter ([`counters`]) |
//! | `eval` | `x \in Nat`, `Int` and their negations over finite integer alternatives; tuples and Cartesian products; `BOOLEAN` as a reducible set; no read of a counter; closed state predicates evaluated once |
//! | `static_set` | members whose condition is false are left out |
//! | `member_domain` | `SUBSET S` binders range over the subsets of `S` as scalars |
//! | `initial_choices` | `Init` choices of a function from `[D -> C]` and `[D -> SUBSET C]` |
//! | `bindings` | a tuple pattern `<<x, y>> \in S` |
//! | `boolean` | a Boolean-valued scalar is a Boolean |
//! | `encode` | Boolean leaves become scalars; counter updates are kept as recipes |
//! | `decode`, `witness` | the counters' values replayed onto a counterexample |
//! | `build_initial` | a symbolic `Init` that assigns whole functions of the layout |
//! | `branches` | the counter assignments; state-level `\E`, `\A` and `\/` and bare state reads as one guard |
//!
//! The probe kind is `property`; the configuration's symmetry is dropped
//! (the proof checks the labeled relation) and deadlock is not checked.
//!
//! # For the slices that build on this one
//!
//! - **R2** (certify, closure, session) binds with [`bind_property`], reads
//!   the model's [`Property`] through [`Property::of`] for
//!   [`Property::counters`] and [`Property::infer_layout`], and rebuilds a
//!   projected counterexample with [`crate::dialect::witness`], which
//!   replays the counters.
//! - **R3** (inferred layouts, [`infer`]) fills the inferred branch of
//!   `layout_types` and the `layout_escape` hook (it records
//!   [`Property::escapes`]), and [`bind_property`] is the trial loop:
//!   [`bind()`] is one trial, taking the previous trial's layout as
//!   `inferred`; [`Probe::trial`] announces every trial after the first.
//! - **N1** (named induction) wraps a [`Property`] in a dialect of its own
//!   and binds it with [`bind()`]. Its `super()` calls are the hooks of the
//!   wrapped [`Property`] (each returns `None` or `false` where the property
//!   model itself defers to the base body; call the base body then), and
//!   every engine call goes through the context's outermost dialect.
//!
//! Ported from `scripts/symbolic/property_proof.py` (`PropertyModel`,
//! whose inferred-layout methods are in [`infer`], and `bind_property`).

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;

use dive_ir::{BuiltinOp, DefScope, Expr, ExprId, JunctionKind, Level, OpRef, QuantKind, StdOp};

use crate::allocate::{Plan, TableOrder};
use crate::bdd::{Bdd, Manager};
use crate::bind::{self, Request};
use crate::branches::{self, Call};
use crate::dialect::{self, Binder, Dialect, EmitBinding, EmitBranch, EmitChoice};
use crate::encode;
use crate::error::{Error, require};
use crate::eval;
use crate::eval::core;
use crate::input::{Profile, SymbolicInput};
use crate::layout;
use crate::limits::Limits;
use crate::model::{Assigned, Bits, Bound, Cx, Env, Point, Types};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::probe::Probe;
use crate::pyrepr::Key;
use crate::report::Ending;
use crate::value::{Atom, Enumeration, Function, Members, Value};
use crate::witness::{self, StateValues, Trace};

use super::counters::{self, Counters, StepRecipe};
use super::infer;

/// The layout operator a property proof reads when the caller names none.
pub const DEFAULT_LAYOUT: &str = "TypeInvariant";

/// The most components of a tuple or Cartesian product.
pub const TUPLE_COMPONENTS: usize = 16;

/// The most alternatives of a tuple or members of a Cartesian product.
pub const TUPLE_LIMIT: u128 = 16_384;

/// The most members of a powerset alphabet a binder ranges over: 4096
/// subsets.
pub use crate::ops::SUBSET_ALPHABET;

/// The most bindings of a tuple pattern's domain.
pub const TUPLE_BINDINGS: usize = 100_000;

/// The most `Init` witnesses the symbolic `Init` expands.
pub const INIT_LIMIT: usize = encode::INIT_LIMIT;

/// A retained closed state predicate.
#[derive(Debug)]
struct Closed {
    /// The states in which it holds.
    value: Bdd,
    /// The partial operator states its evaluation recorded, by refusal:
    /// every later reading records or refuses them again.
    partials: Vec<(String, Bdd)>,
}

/// The property dialect: `PropertyModel`'s overrides and state.
///
/// The dialect keeps the model's mutable state (counters and their recipes,
/// the closed guards) in cells, since hooks take `&self`.
#[derive(Debug)]
pub struct Property {
    /// The definitions a closed state predicate is the body of.
    closed_state_predicates: BTreeSet<ExprId>,
    /// The closed state predicates evaluated so far.
    closed_guard_values: RefCell<OrderedMap<ExprId, Closed>>,
    /// The projected counters and their recipes.
    counters: RefCell<Counters>,
    /// The points decoded by the witness in progress.
    trace_points: RefCell<Vec<Point>>,
    /// Whether the layout is inferred from `Init` (no layout named and no
    /// top-level `TypeInvariant`).
    infer_layout: bool,
    /// The previous trial's inferred layout.
    inferred: Option<Types>,
    /// Alternatives enabled assignments escape an inferred layout to, by
    /// variable name.
    escapes: RefCell<infer::Escapes>,
    /// The encoded states of an inferred layout, once an escape needs them.
    layout_domain: RefCell<Option<Bdd>>,
    /// Whether `Init` is being read as whole functions of the layout.
    symbolic_function_init: Cell<bool>,
}

impl Property {
    /// The dialect for a proof over `input` with the layout operator
    /// `layout` (none: `TypeInvariant`, or an inferred layout when the
    /// specification has none), and the previous trial's inferred layout.
    #[must_use]
    pub fn new(input: &SymbolicInput, layout: Option<&str>, inferred: Option<Types>) -> Self {
        let defs = input.ir.defs();
        let closed_state_predicates = defs
            .iter()
            .filter(|def| {
                matches!(def.scope, DefScope::TopLevel)
                    && def.level == Level::State
                    && def.params.is_empty()
            })
            .map(|def| def.body)
            .collect();
        let infer_layout = layout.is_none()
            && !defs
                .iter()
                .any(|def| def.name == DEFAULT_LAYOUT && matches!(def.scope, DefScope::TopLevel));
        Self {
            closed_state_predicates,
            closed_guard_values: RefCell::new(OrderedMap::new()),
            counters: RefCell::new(Counters::default()),
            trace_points: RefCell::new(Vec::new()),
            infer_layout,
            inferred,
            escapes: RefCell::new(OrderedMap::new()),
            layout_domain: RefCell::new(None),
            symbolic_function_init: Cell::new(false),
        }
    }

    /// The dialect over an inferred layout although a layout operator is
    /// declared, after that one is found unusable.
    fn over_inferred(input: &SymbolicInput, inferred: Option<Types>) -> Self {
        Self {
            infer_layout: true,
            ..Self::new(input, None, inferred)
        }
    }

    /// The property dialect of `bound`, when it was bound by one.
    #[must_use]
    pub fn of(bound: &Bound) -> Option<&Self> {
        bound.dialect.as_any().downcast_ref::<Self>()
    }

    /// Whether the layout is inferred.
    #[must_use]
    pub fn infer_layout(&self) -> bool {
        self.infer_layout
    }

    /// The projected counters, by variable.
    #[must_use]
    pub fn counters(&self) -> BTreeSet<dive_ir::VarId> {
        self.counters.borrow().vars.clone()
    }

    /// Whether `var` is a projected counter. The borrow ends with the call,
    /// so no borrow is held while a walk's `emit` records recipes.
    fn is_counter(&self, var: dive_ir::VarId) -> bool {
        self.counters.borrow().vars.contains(&var)
    }

    /// Whether the model has projected counters.
    fn has_counters(&self) -> bool {
        !self.counters.borrow().vars.is_empty()
    }

    /// The counters and the recipes recorded while the model was bound.
    #[must_use]
    pub fn recipes(&self) -> Counters {
        self.counters.borrow().clone()
    }

    /// The alternatives enabled assignments escape the inferred layout to,
    /// by variable name, each in the order first found. Empty unless the
    /// layout is inferred.
    #[must_use]
    pub fn escapes(&self) -> infer::Escapes {
        self.escapes.borrow().clone()
    }

    /// `self.subset_choices(members)`: [`ops::subset_choices`].
    ///
    /// # Errors
    ///
    /// The refusals of [`ops::subset_choices`].
    pub fn subset_choices(cx: &mut Cx<'_>, members: &Value) -> Result<Value, Error> {
        ops::subset_choices(cx, members)
    }

    /// `x \in Nat`, `x \in Int` and their negations, when `right` is one of
    /// those sets.
    fn integer_membership(
        cx: &mut Cx<'_>,
        op: BuiltinOp,
        left: ExprId,
        right: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        let set = match &eval::node(cx.ir, right)?.expr {
            Expr::Apply {
                callee:
                    OpRef::Std(set @ (StdOp::NaturalsNat | StdOp::IntegersNat | StdOp::IntegersInt)),
                args,
            } if args.is_empty() => *set,
            _ => return Ok(None),
        };
        let value = eval::eval(cx, left, env, assigned)?;
        let message = "integer membership requires finite integer alternatives";
        let Value::Atom(atom) = value else {
            return Err(Error::refusal(message));
        };
        require(
            atom.0
                .keys()
                .all(|key| matches!(key, Key::Int(_) | Key::BigInt(_))),
            message,
        )?;
        let signed = set == StdOp::IntegersInt;
        let terms: Vec<Bdd> = atom
            .0
            .iter()
            .filter(|(key, _)| {
                signed
                    || matches!(key, Key::Int(value) if *value >= 0)
                    || matches!(key, Key::BigInt(value) if value.sign() != num_bigint::Sign::Minus)
            })
            .map(|(_, when)| when.clone())
            .collect();
        let present = cx.manager.any(&terms)?;
        Ok(Some(Value::Bool(if op == BuiltinOp::NotIn {
            cx.manager.not(&present)?
        } else {
            present
        })))
    }

    /// A tuple (`Tuple`) or a Cartesian product (`Cartesian`) of finite
    /// scalars.
    fn tuple(
        cx: &mut Cx<'_>,
        items: &[ExprId],
        cartesian: bool,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Value, Error> {
        let mut values = Vec::with_capacity(items.len());
        for &item in items {
            values.push(eval::eval(cx, item, env, assigned)?);
        }
        if !cartesian {
            // A set component of a tuple is one scalar alternative: the
            // subset it is.
            for value in &mut values {
                if let Value::Members(_) = value {
                    let keys = dialect::static_set(cx, value)?;
                    *value = ground(cx, Key::Subset(keys));
                }
            }
        }
        let message = "expected finite scalar tuple components";
        require(
            !values.is_empty() && values.len() <= TUPLE_COMPONENTS,
            message,
        )?;
        let mut components: Vec<&OrderedMap<Key, Bdd>> = Vec::with_capacity(values.len());
        let mut certified = true;
        for value in &values {
            match (value, cartesian) {
                (Value::Members(members), true) => {
                    certified &= members.enumeration != Enumeration::Unproved;
                    components.push(&members.items);
                }
                (Value::Atom(atom), false) => components.push(&atom.0),
                _ => return Err(Error::refusal(message)),
            }
        }
        let total = components.iter().fold(1_u128, |product, component| {
            product.saturating_mul(u128::try_from(component.len()).unwrap_or(u128::MAX))
        });
        require(
            total <= TUPLE_LIMIT,
            "tuple domain exceeds 16384 alternatives",
        )?;
        let mut result = OrderedMap::new();
        if total > 0 {
            let sizes: Vec<usize> = components.iter().map(|component| component.len()).collect();
            let mut positions = vec![0_usize; sizes.len()];
            loop {
                let mut keys = Vec::with_capacity(sizes.len());
                let mut terms = Vec::with_capacity(sizes.len());
                for (component, &position) in components.iter().zip(&positions) {
                    let Some((key, when)) = component.get_index(position) else {
                        return Err(Error::Bug(
                            "a tuple choice outside its component".to_owned(),
                        ));
                    };
                    keys.push(key.clone());
                    terms.push(when.clone());
                }
                let active = cx.manager.conjunction(&terms)?;
                if !cx.manager.is_false(&active) {
                    result.insert(Key::Tuple(keys), active);
                }
                if !advance(&mut positions, &sizes) {
                    break;
                }
            }
        }
        Ok(if cartesian {
            let enumeration = if certified {
                Enumeration::Unique
            } else {
                Enumeration::Unproved
            };
            Members::new(result, enumeration).into()
        } else {
            Atom(result).into()
        })
    }

    /// `as_scalar` of `PropertyModel.encode`: Boolean leaves become
    /// Boolean-valued scalars, functions are rebuilt around their members,
    /// and every other value is kept as it is (with its identity).
    fn as_scalar(cx: &mut Cx<'_>, value: &Value) -> Result<Value, Error> {
        match value {
            Value::Bool(function) => ops::boolean_atom(cx, function),
            Value::Function(function) => {
                let mut members = OrderedMap::new();
                for (key, member) in function.0.iter() {
                    let member = cx.nested(|cx| Self::as_scalar(cx, member))?;
                    members.insert(key.clone(), member);
                }
                Ok(Function(members).into())
            }
            other => Ok(other.clone()),
        }
    }

    /// One witness that assigns nothing, guarded by the formula's value.
    fn guard(cx: &mut Cx<'_>, call: &Call<'_>, emit: &mut EmitBranch<'_>) -> Result<bool, Error> {
        let value = branches::formula(cx, call)?;
        let holds = dialect::boolean(cx, &value)?;
        let active = cx.manager.and(&call.guard, &holds)?;
        emit(cx, active, call.assigned)?;
        Ok(true)
    }

    /// The symbolic `Init`: each witness's bits are functions of the state
    /// bits, and the initial states are those equal to their own image.
    fn symbolic_initial(cx: &mut Cx<'_>, init: ExprId) -> Result<(), Error> {
        let env = Env::default();
        let unassigned = Assigned::new();
        let call = Call {
            expr: init,
            env: &env,
            init: true,
            guard: cx.manager.constant(true),
            assigned: &unassigned,
            action_conjunct: false,
        };
        let mut index = 0_usize;
        dialect::branches(cx, &call, &mut |cx, guard, assignments| {
            require(index < INIT_LIMIT, "Init exceeds 100000 expanded witnesses")?;
            index += 1;
            if cx.manager.is_false(&guard) {
                return Ok(());
            }
            let bits = dialect::encode(cx, assignments, None)?;
            let mut terms = Vec::with_capacity(bits.len());
            for (bit, value) in bits.iter() {
                let current = cx.manager.current(*bit)?;
                terms.push(cx.manager.equiv(&current, value)?);
            }
            let fixed = cx.manager.conjunction(&terms)?;
            let states = cx.manager.and(&guard, &fixed)?;
            cx.model.initial = cx.manager.or(&cx.model.initial, &states)?;
            Ok(())
        })
    }
}

/// The scalar that is exactly `key`: Python's `Atom({key: self.b.true})`.
fn ground(cx: &mut Cx<'_>, key: Key) -> Value {
    let truth = cx.manager.constant(true);
    Atom::from_iter([(key, truth)]).into()
}

/// The next combination of `positions` below `sizes`, the last position
/// varying fastest: `itertools.product`'s order. `false` after the last.
fn advance(positions: &mut [usize], sizes: &[usize]) -> bool {
    for (position, size) in positions.iter_mut().zip(sizes).rev() {
        *position += 1;
        if *position < *size {
            return true;
        }
        *position = 0;
    }
    false
}

/// `assigned` with `var` set to `value`, appended after the others.
fn extended(assigned: &Assigned, var: dive_ir::VarId, value: Value) -> Assigned {
    let mut result = assigned.clone();
    result.insert(var, value);
    result
}

impl Property {
    /// Reads a closed state predicate through the retained values. `None`
    /// leaves the reading to ordinary evaluation.
    fn closed_guard(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        let hit = self
            .closed_guard_values
            .borrow()
            .get(&expr)
            .map(|closed| (closed.value.clone(), closed.partials.clone()));
        if let Some((value, partials)) = hit {
            // They were met in action position, where every disjunct is
            // explored. An expression short-circuits, so it is read again.
            if !partials.is_empty() && !cx.action_formula {
                return Ok(None);
            }
            // The failing states are those of the states this reading
            // looks at, as for an expression evaluated here.
            for (reason, bad) in &partials {
                ops::partial(cx, bad, reason)?;
            }
            return Ok(Some(Value::Bool(value)));
        }
        // Without a table to record in, a value computed under no context
        // would refuse for states this reading never looks at.
        if cx.model.deferring.is_none() {
            return Ok(None);
        }
        // The retained value is read under every context and in action
        // position too, so it is computed under none, exploring every
        // disjunct: a partial operator is recorded wherever it can fail.
        let saved = cx.context.take();
        let action = std::mem::replace(&mut cx.action_formula, true);
        cx.model.partial_logs.push(OrderedMap::new());
        let value = eval::base(cx, expr, env, assigned);
        let log = cx.model.partial_logs.pop().unwrap_or_default();
        cx.context = saved;
        cx.action_formula = action;
        let value = value?;
        if let Value::Bool(function) = &value {
            self.closed_guard_values.borrow_mut().insert(
                expr,
                Closed {
                    value: function.clone(),
                    partials: log
                        .iter()
                        .map(|((_, reason), bad)| (reason.clone(), bad.clone()))
                        .collect(),
                },
            );
        }
        Ok(Some(value))
    }
}

impl Dialect for Property {
    fn cache_mark(&self) -> usize {
        self.closed_guard_values.borrow().len()
    }

    fn cache_rewind(&self, mark: usize) {
        let mut values = self.closed_guard_values.borrow_mut();
        while values.len() > mark {
            let Some(last) = values.get_index(values.len() - 1).map(|(expr, _)| *expr) else {
                break;
            };
            values.remove(&last);
        }
    }

    fn defers_partials(&self) -> bool {
        true
    }

    fn kind(&self) -> &'static str {
        "property"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn cluster_record_fields(&self) -> bool {
        true
    }

    fn layout_expression(&self, cx: &mut Cx<'_>, name: &str) -> Result<Option<ExprId>, Error> {
        let defs: Vec<usize> = cx
            .ir
            .defs()
            .iter()
            .enumerate()
            .filter(|(_, def)| def.name == name && matches!(def.scope, DefScope::TopLevel))
            .map(|(index, _)| index)
            .collect();
        let &[index] = defs.as_slice() else {
            return Err(Error::refusal(format!(
                "expected one source layout operator named {name}"
            )));
        };
        let def = dive_ir::DefId(
            u32::try_from(index).map_err(|_| Error::Bug("a definition beyond 2^32".to_owned()))?,
        );
        let (body, _) = core::call(cx, def, &[], &Env::default(), &Assigned::new())?;
        Ok(Some(body))
    }

    fn layout_types(&self, cx: &mut Cx<'_>, name: Option<&str>) -> Result<Option<Types>, Error> {
        if !self.infer_layout {
            return layout::layout_types(cx, Some(name.unwrap_or(DEFAULT_LAYOUT))).map(Some);
        }
        if let Some(inferred) = &self.inferred {
            return Ok(Some(inferred.clone()));
        }
        infer::initial_layout(cx).map(Some)
    }

    fn layout_escape(
        &self,
        cx: &mut Cx<'_>,
        path: &crate::model::Path,
        outside: &OrderedMap<Key, Bdd>,
        guard: Option<&Bdd>,
        reason: &'static str,
    ) -> Result<bool, Error> {
        let _ = reason;
        let Some(guard) = guard else {
            return Ok(false);
        };
        if !self.infer_layout {
            return Ok(false);
        }
        for sources in infer::escape(
            cx,
            &self.layout_domain,
            &self.escapes,
            path,
            outside,
            guard,
            true,
        )? {
            cx.model.add_invalid(cx.manager, &sources)?;
        }
        Ok(true)
    }

    fn complete_layout(&self, cx: &mut Cx<'_>, found: &mut Types) -> Result<bool, Error> {
        let mut counters = BTreeSet::new();
        for index in 0..cx.model.names.len() {
            let var = dive_ir::VarId(
                u32::try_from(index)
                    .map_err(|_| Error::Bug("a state variable beyond 2^32".to_owned()))?,
            );
            if !found.contains_key(&var) {
                counters.insert(var);
            }
        }
        // A counter's values are not bounded by the layout, where TLC's
        // integers stop at 2^31 - 1; the TLC profile refuses every one.
        if let Some(&var) = counters.first()
            && cx.model.doc.profile == Profile::Tlc
        {
            let name = usize::try_from(var.0)
                .ok()
                .and_then(|index| cx.model.names.get(index))
                .map_or("", String::as_str);
            return Err(Error::refusal(format!(
                "projected integer counter {name} in the TLC profile"
            )));
        }
        // A singleton coordinate keeps trace decoding and every assignment
        // complete. Only the base, step and UNCHANGED rules assign it.
        let truth = cx.manager.constant(true);
        for &var in &counters {
            found.insert(
                var,
                Members::from_iter([(Key::Int(0), truth.clone())]).into(),
            );
        }
        self.counters.borrow_mut().vars = counters;
        Ok(true)
    }

    fn eval(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        let ir = cx.ir;
        match &eval::node(ir, expr)?.expr {
            Expr::Builtin {
                op: op @ (BuiltinOp::In | BuiltinOp::NotIn),
                args,
            } => {
                if let &[left, right] = &**args
                    && let Some(value) =
                        Self::integer_membership(cx, *op, left, right, env, assigned)?
                {
                    return Ok(Some(value));
                }
            }
            Expr::Cartesian(items) => return Self::tuple(cx, items, true, env, assigned).map(Some),
            Expr::Tuple(items) => return Self::tuple(cx, items, false, env, assigned).map(Some),
            Expr::Var { var, .. } if self.is_counter(*var) => {
                let name = cx.model.names.get(var.index()).cloned().unwrap_or_default();
                return Err(Error::refusal(format!("projected integer is read: {name}")));
            }
            _ => {}
        }
        // A nullary operator denotes one Boolean function on this revision's
        // fixed state bits. Keep it only after the layout and Init, when no
        // lexical arguments or pending primed assignments are in scope, and
        // outside an assignment's right side, where a CHOOSE in it is
        // checked against the assignment's path condition only.
        if !cx.model.reading_init
            && cx.model.choose_guard.is_none()
            && env.no_locals()
            && !cx.model.priming
            && env.at.is_none()
            && assigned.is_empty()
            && self.closed_state_predicates.contains(&expr)
        {
            return self.closed_guard(cx, expr, env, assigned);
        }
        Ok(None)
    }

    fn static_set(&self, cx: &mut Cx<'_>, value: &Value) -> Result<Option<Vec<Key>>, Error> {
        let Value::Members(members) = value else {
            return Ok(None);
        };
        let live: Members = members
            .items
            .iter()
            .filter(|(_, when)| !cx.manager.is_false(when))
            .map(|(key, when)| (key.clone(), when.clone()))
            .collect();
        ops::static_set(cx, &live.into()).map(Some)
    }

    fn member_domain(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        let domain = eval::eval(cx, expr, env, assigned)?;
        match &domain {
            Value::PowerSet(powerset) => Self::subset_choices(cx, &powerset.domain).map(Some),
            _ => Ok(Some(domain)),
        }
    }

    fn initial_choices(
        &self,
        cx: &mut Cx<'_>,
        domain: &Value,
        emit: &mut EmitChoice<'_>,
    ) -> Result<bool, Error> {
        let Value::FunctionSpace(space) = domain else {
            return Ok(false);
        };
        let keys = dialect::static_set(cx, &space.domain)?;
        let truth = cx.manager.constant(true);
        if keys.is_empty() {
            emit(cx, truth, Function::default().into())?;
            return Ok(true);
        }
        let codomain = match &space.codomain {
            Value::PowerSet(powerset) => Self::subset_choices(cx, &powerset.domain)?,
            other => other.clone(),
        };
        require(
            matches!(codomain, Value::Members(_)),
            "unsupported Init function codomain",
        )?;
        let values = dialect::static_set(cx, &codomain)?;
        // Bounded before any combination is generated, also for a singleton
        // codomain.
        let combinations = u32::try_from(keys.len())
            .ok()
            .and_then(|count| u128::try_from(values.len()).ok()?.checked_pow(count));
        require(
            keys.len() <= 1024
                && (values.len() <= 1 || keys.len() <= 16)
                && combinations.is_some_and(|total| total <= 65_536),
            "Init function exceeds finite enumeration budget",
        )?;
        if values.is_empty() {
            return Ok(true);
        }
        let sizes = vec![values.len(); keys.len()];
        let mut positions = vec![0_usize; keys.len()];
        loop {
            let mut function = OrderedMap::new();
            for (key, &position) in keys.iter().zip(&positions) {
                let value = ops::bound_value(cx, &values[position])?;
                function.insert(key.clone(), value);
            }
            emit(cx, truth.clone(), Function(function).into())?;
            if !advance(&mut positions, &sizes) {
                return Ok(true);
            }
        }
    }

    fn bindings(
        &self,
        cx: &mut Cx<'_>,
        binder: &Binder<'_>,
        env: &Env,
        assigned: &Assigned,
        emit: &mut EmitBinding<'_>,
    ) -> Result<bool, Error> {
        if !binder.bounds.iter().any(|bound| bound.tuple) {
            return Ok(false);
        }
        let [bound] = binder.bounds else {
            return Err(Error::refusal("tuple pattern mixed with other binders"));
        };
        let slots = &bound.vars;
        let distinct: BTreeSet<_> = slots.iter().collect();
        let Some(domain) = bound
            .domain
            .filter(|_| !slots.is_empty() && distinct.len() == slots.len())
        else {
            return Err(Error::refusal(
                "expected distinct names in a bounded tuple pattern",
            ));
        };
        let domain = match binder.known_domains {
            Some(known) => known
                .first()
                .cloned()
                .ok_or_else(|| Error::Bug("a tuple binder without its known domain".to_owned()))?,
            None => eval::eval(cx, domain, env, assigned)?,
        };
        let members = match &domain {
            Value::Members(members) if members.items.len() <= TUPLE_BINDINGS => Rc::clone(members),
            _ => return Err(Error::refusal("tuple binder requires a finite domain")),
        };
        for (key, guard) in members.items.iter() {
            if cx.manager.is_false(guard) {
                continue;
            }
            let components = match key {
                Key::Tuple(components) if components.len() == slots.len() => components,
                _ => {
                    return Err(Error::refusal(
                        "tuple binder arity differs from domain element",
                    ));
                }
            };
            let mut scope = env.clone();
            for (slot, component) in slots.iter().zip(components) {
                let value = ops::bound_value(cx, component)?;
                scope.locals.insert(*slot, value);
            }
            emit(cx, std::slice::from_ref(key), guard.clone(), &scope)?;
        }
        Ok(true)
    }

    fn boolean(&self, cx: &mut Cx<'_>, value: &Value) -> Result<Option<Bdd>, Error> {
        let _ = cx;
        let Value::Atom(atom) = value else {
            return Ok(None);
        };
        if atom.0.len() == 2
            && atom.0.contains_key(&Key::Bool(false))
            && let Some(truth) = atom.0.get(&Key::Bool(true))
        {
            return Ok(Some(truth.clone()));
        }
        Ok(None)
    }

    fn encode(
        &self,
        cx: &mut Cx<'_>,
        assigned: &Assigned,
        guard: Option<&Bdd>,
    ) -> Result<Option<Bits>, Error> {
        let mut values = Assigned::new();
        for (var, value) in assigned.iter() {
            values.insert(*var, Self::as_scalar(cx, value)?);
        }
        let recipes = counters::split(&self.counters.borrow(), &values, cx.model.names.len());
        for var in recipes.keys() {
            let placeholder = ops::atom(cx, &Key::Int(0))?;
            values.insert(*var, placeholder);
        }
        let bits = encode::encode(cx, &values, guard)?;
        if self.has_counters() {
            match guard {
                None => {
                    let mut point = Vec::with_capacity(bits.len());
                    for (bit, value) in bits.iter() {
                        point.push((*bit, cx.manager.is_true(value)));
                    }
                    let cube = cx.manager.cube(&point)?;
                    self.counters.borrow_mut().initial.push((cube, recipes));
                }
                Some(guard) => {
                    let mut change = Bits::new();
                    for (bit, value) in bits.iter() {
                        if *value != cx.manager.current(*bit)? {
                            change.insert(*bit, value.clone());
                        }
                    }
                    self.counters.borrow_mut().steps.push(StepRecipe {
                        guard: guard.clone(),
                        change,
                        updates: recipes,
                    });
                }
            }
        }
        Ok(Some(bits))
    }

    fn decode(&self, cx: &mut Cx<'_>, point: &Point) -> Result<Option<StateValues>, Error> {
        let _ = cx;
        if self.has_counters() {
            self.trace_points.borrow_mut().push(point.clone());
        }
        Ok(None)
    }

    fn witness(
        &self,
        cx: &mut Cx<'_>,
        layers: &[Bdd],
        target: &Bdd,
        ending: &Ending,
    ) -> Result<Option<Trace>, Error> {
        self.trace_points.borrow_mut().clear();
        let mut trace = witness::witness(cx, layers, target, ending)?;
        let counters = self.counters.borrow().clone();
        if counters.vars.is_empty() {
            return Ok(Some(trace));
        }
        let mut points = self.trace_points.borrow().clone();
        points.reverse();
        counters::replay(cx, &counters, &points, &mut trace)?;
        Ok(Some(trace))
    }

    fn build_initial(&self, cx: &mut Cx<'_>, init: ExprId) -> Result<bool, Error> {
        if self.has_counters() {
            return Ok(false);
        }
        self.symbolic_function_init.set(true);
        let attempt = Self::symbolic_initial(cx, init);
        self.symbolic_function_init.set(false);
        match attempt {
            Ok(()) => Ok(true),
            Err(error) if error.is_unsupported() => {
                cx.model.initial = cx.manager.constant(false);
                encode::build_initial(cx, init)?;
                Ok(true)
            }
            Err(error) => Err(error),
        }
    }

    fn branches(
        &self,
        cx: &mut Cx<'_>,
        call: &Call<'_>,
        emit: &mut EmitBranch<'_>,
    ) -> Result<bool, Error> {
        let ir = cx.ir;
        let node = eval::node(ir, call.expr)?;
        let assigned = call.assigned;
        if call.init
            && self.symbolic_function_init.get()
            && let Expr::Builtin {
                op: BuiltinOp::In,
                args,
            } = &node.expr
            && let &[left, right] = &**args
            && let Expr::Var { var, primed: false } = &eval::node(ir, left)?.expr
            && !assigned.contains_key(var)
            && let Some(Value::FunctionSpace(bound)) = cx.model.types.get(var)
            && matches!(bound.codomain, Value::Members(_))
        {
            let bound = Value::FunctionSpace(Rc::clone(bound));
            let domain = branches::within(cx, call, |cx| {
                dialect::member_domain(cx, right, call.env, assigned)
            })?;
            if bound == domain {
                // These bits range over every function in the bound.
                // Membership rules out padding, and the remaining Init
                // clauses still run in the same assigned environment.
                let value = cx.model.state.get(var).cloned().ok_or_else(|| {
                    Error::Bug("a state variable without a layout value".to_owned())
                })?;
                let inside = ops::contains(cx, &value, &domain)?;
                let active = cx.manager.and(&call.guard, &inside)?;
                emit(cx, active, &extended(assigned, *var, value))?;
                return Ok(true);
            }
        }
        if let Expr::Builtin {
            op: BuiltinOp::Eq,
            args,
        } = &node.expr
            && let &[left, right] = &**args
            && let Expr::Var { var, primed } = &eval::node(ir, left)?.expr
            && *primed != call.init
            && self.is_counter(*var)
        {
            let name = cx.model.names.get(var.index()).cloned().unwrap_or_default();
            require(
                !assigned.contains_key(var),
                &format!("duplicate assignment {name}"),
            )?;
            let update = counters::assignment(cx, *var, &name, call.init, right)?;
            emit(
                cx,
                call.guard.clone(),
                &extended(assigned, *var, Value::IntegerUpdate(update)),
            )?;
            return Ok(true);
        }
        // These tests constrain an existing assignment. A named proof needs
        // the union of possible states, so overlapping pure disjuncts can
        // share it.
        let state_formula = matches!(node.level, Level::Constant | Level::State);
        let pure = match &node.expr {
            Expr::Quant { kind, .. } => !call.init || *kind == QuantKind::Forall,
            Expr::Junction {
                kind: JunctionKind::Or,
                ..
            } => !call.init,
            _ => false,
        };
        if state_formula && pure {
            return Self::guard(cx, call, emit);
        }
        if !call.init && matches!(node.expr, Expr::Var { .. } | Expr::FcnApply { .. }) {
            return Self::guard(cx, call, emit);
        }
        Ok(false)
    }
}

/// One bind of `input` for a proof of `property` with `dialect`, framed for
/// the probe: [`Probe::begin`] with the dialect's kind, the property model's
/// checks and [`bind::source_model`], then [`bind::bound`];
/// [`Probe::failed`] on an error. The dialect is a [`Property`] or one that
/// wraps it (named induction); `layout` is the layout operator the caller
/// named, if any.
///
/// # Errors
///
/// The refusal `expected one configured invariant named <property>`, the
/// bind's refusals, or a stop.
pub fn bind(
    manager: &mut Manager,
    input: &SymbolicInput,
    layout: Option<&str>,
    property: &str,
    dialect: Box<dyn Dialect>,
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<Bound, Error> {
    probe.begin(dialect.kind());
    let result =
        trial(manager, input, layout, property, dialect, limits, probe).and_then(|mut bound| {
            bind::bound(manager, &mut bound, limits, probe)?;
            Ok(bound)
        });
    if let Err(error) = &result {
        probe.failed(error);
    }
    result
}

/// The bind of one trial, without the probe frame.
fn trial(
    manager: &mut Manager,
    input: &SymbolicInput,
    layout: Option<&str>,
    property: &str,
    dialect: Box<dyn Dialect>,
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<Bound, Error> {
    let selected: Vec<_> = input
        .invariants
        .iter()
        .filter(|invariant| invariant.name == property)
        .cloned()
        .collect();
    require(
        selected.len() == 1,
        &format!("expected one configured invariant named {property}"),
    )?;
    // The proof checks the labeled relation. Symmetry is a search
    // reduction, so it is dropped once the exporter has bound the original
    // configuration.
    let mut doc = input.clone();
    doc.invariants = selected;
    doc.check_deadlock = false;
    doc.symmetry = None;
    let request = Request {
        input: &doc,
        type_invariant: layout,
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let plan = Plan {
        order_by_path: false,
        table_order: Some(TableOrder::Inner),
        state_bit_limit: bind::SEARCH_BIT_LIMIT,
    };
    bind::source_model(manager, &request, dialect, &plan, limits, probe)
}

/// Binds `input` for a proof of `property` with the layout operator
/// `layout`: `bind_property`.
///
/// A layout the caller names, or the specification's `TypeInvariant`, is
/// bound once. An inferred layout is a trial: the relation is used for a
/// proof or a witness only once no enabled assignment escapes the trial's
/// layout; otherwise the next trial binds over the layout grown by the
/// escapes ([`infer::grow_layout`]), announced to the probe with
/// [`Probe::trial`], up to [`infer::TRIALS`] trials.
///
/// # Errors
///
/// As [`bind()`], the refusals of [`infer::grow_layout`], and
/// `cannot certify inferred finite layout: enabled assignment leaves bounds
/// for <variables>` after the last trial.
pub fn bind_property(
    manager: &mut Manager,
    input: &SymbolicInput,
    layout: Option<&str>,
    property: &str,
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<Bound, Error> {
    trials(manager, input, layout, false, property, limits, probe)
}

/// [`bind_property`] over an inferred layout although the layout operator
/// `layout` (none: `TypeInvariant`) is declared, after it gave `refusal`, as
/// a type invariant over `Nat` does. The refusal stands when no such
/// operator is declared or the inferred layout does not bind either.
pub(crate) fn bind_inferred(
    manager: &mut Manager,
    input: &SymbolicInput,
    layout: Option<&str>,
    property: &str,
    limits: &Limits,
    refusal: Error,
    probe: &mut dyn Probe,
) -> Result<Bound, Error> {
    let name = layout.unwrap_or(DEFAULT_LAYOUT);
    let declared = input
        .ir
        .defs()
        .iter()
        .any(|def| def.name == name && matches!(def.scope, DefScope::TopLevel));
    if !declared {
        return Err(refusal);
    }
    match trials(manager, input, None, true, property, limits, probe) {
        Err(error) if error.is_unsupported() => Err(refusal),
        bound => bound,
    }
}

/// The trials of [`bind_property`]; `force` infers the layout even when one
/// is declared.
fn trials(
    manager: &mut Manager,
    input: &SymbolicInput,
    layout: Option<&str>,
    force: bool,
    property: &str,
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<Bound, Error> {
    let mut inferred = None;
    let mut escaped = infer::Escapes::new();
    for number in 0..infer::TRIALS {
        if number > 0 {
            let announced = crate::probe::property_infer::escapes(&*probe, &escaped)?;
            probe.trial(&announced);
        }
        let dialect = Box::new(if force {
            Property::over_inferred(input, inferred.take())
        } else {
            Property::new(input, layout, inferred.take())
        });
        let mut bound = bind(manager, input, layout, property, dialect, limits, probe)?;
        escaped = Property::of(&bound)
            .ok_or_else(|| Error::Bug("a property bind without its dialect".to_owned()))?
            .escapes();
        if escaped.is_empty() {
            return Ok(bound);
        }
        let Bound { model, dialect } = &mut bound;
        let ir = std::sync::Arc::clone(&model.doc.ir);
        let mut cx = Cx::new(&ir, manager, model, &**dialect, limits, probe);
        match infer::grow_layout(&mut cx, &escaped) {
            Ok(types) => inferred = Some(types),
            Err(error) => {
                probe.failed(&error);
                return Err(error);
            }
        }
    }
    let error = infer::gave_up(&escaped);
    probe.failed(&error);
    Err(error)
}

#[cfg(test)]
mod tests {
    use crate::ops::combinations;

    #[test]
    fn combinations_follow_itertools() {
        assert_eq!(combinations(3, 0), vec![Vec::<usize>::new()]);
        assert_eq!(
            combinations(4, 2),
            vec![
                vec![0, 1],
                vec![0, 2],
                vec![0, 3],
                vec![1, 2],
                vec![1, 3],
                vec![2, 3]
            ]
        );
        assert_eq!(combinations(2, 3), Vec::<Vec<usize>>::new());
        assert_eq!(combinations(3, 3), vec![vec![0, 1, 2]]);
    }
}
