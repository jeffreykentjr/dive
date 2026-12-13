//! The state of one bound model and the context every engine function takes.
//!
//! The Python engine keeps everything on one object, `SourceModel`, and
//! specialises it by subclassing. The port splits that object in three:
//!
//! - [`Model`]: the data, field for field what `SourceModel` holds;
//! - [`Dialect`]: the methods a subclass overrides, as hooks;
//! - the functions of the other modules, which take a [`Cx`] that lends them
//!   the manager, the model, the dialect, the limits and the probe.
//!
//! A [`Bound`] is a model with the dialect that built it; a session keeps the
//! previous revision's `Bound` to reuse its layers.
//!
//! The file belongs to the scaffold. The spine slices (K1 to K6) settle the
//! field types as they fill the modules that read them; after K7 it changes
//! only by a PR of its own.

use std::collections::BTreeSet;
use std::rc::Rc;

use dive_bdd::ImagePart;
use dive_ir::{DefId, Ir, Slot, VarId};
use num_bigint::BigUint;

use crate::bdd::{Bdd, Bit, Manager};
use crate::dialect::Dialect;
use crate::error::{Coord, Error};
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::ordered::OrderedMap;
use crate::probe::Probe;
use crate::pyrepr::Key;
use crate::value::Value;

/// A field of the layout: the variable's name as [`Key::Model`], then the
/// function indices that lead to the field.
pub type Path = Vec<Key>;

/// The finite bound of each state variable, in the order the layout
/// invariant declares them.
pub type Types = OrderedMap<VarId, Value>;

/// The state variables assigned so far on one branch, in assignment order.
pub type Assigned = OrderedMap<VarId, Value>;

/// The value of every state bit, by position.
pub type Point = Vec<bool>;

/// The function each assigned bit takes in the next state.
pub type Bits = OrderedMap<Bit, Bdd>;

/// A deterministic simultaneous assignment: the changed bits with their
/// next-state functions. Two witnesses with the same effect share one image.
pub type Effect = Rc<[(Bit, Bdd)]>;

/// The relation partitions of one effect.
pub type Parts = Rc<[ImagePart<Bdd>]>;

/// The bindings an expression is evaluated under.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Env {
    /// Bound variables, operator arguments and `LET` values of the current
    /// frame, by slot.
    pub locals: OrderedMap<Slot, Value>,
    /// `@` and the marks of stale bindings, behind one pointer so that an
    /// environment stays small on the engine stack.
    extra: Option<Rc<Extra>>,
}

/// The rarely bound parts of an [`Env`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Extra {
    /// The value `@` stands for inside an `EXCEPT` update.
    at: Option<Value>,
    /// Whether `at` was bound outside `e'`.
    at_stale: bool,
    /// The slots of [`Env::locals`] bound outside `e'` to an operator
    /// argument or `LET` value above constant level: they hold the current
    /// state's value, so `e'` refuses to read them.
    stale: BTreeSet<Slot>,
}

impl Env {
    /// The value `@` stands for inside an `EXCEPT` update.
    #[must_use]
    pub fn at(&self) -> Option<&Value> {
        self.extra.as_ref().and_then(|extra| extra.at.as_ref())
    }

    /// Binds `@` to `value`; `stale` when it is bound outside `e'`.
    pub fn set_at(&mut self, value: Value, stale: bool) {
        let extra = Rc::make_mut(self.extra.get_or_insert_with(Rc::default));
        extra.at = Some(value);
        extra.at_stale = stale;
    }

    /// Whether `@` was bound outside `e'`.
    #[must_use]
    pub fn at_stale(&self) -> bool {
        self.extra.as_ref().is_some_and(|extra| extra.at_stale)
    }

    /// Whether `slot` holds a current-state value that `e'` must not read.
    #[must_use]
    pub fn is_stale(&self, slot: Slot) -> bool {
        self.extra
            .as_ref()
            .is_some_and(|extra| extra.stale.contains(&slot))
    }

    /// Records whether `slot` holds a current-state value that `e'` must not
    /// read.
    pub fn mark_stale(&mut self, slot: Slot, stale: bool) {
        if stale {
            let extra = Rc::make_mut(self.extra.get_or_insert_with(Rc::default));
            extra.stale.insert(slot);
        } else if self.is_stale(slot)
            && let Some(extra) = self.extra.as_mut()
        {
            Rc::make_mut(extra).stale.remove(&slot);
            if **extra == Extra::default() {
                self.extra = None;
            }
        }
    }
}

/// The bits and alphabet of one layout field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf {
    /// The field's bits, least significant first. A set member has one.
    pub bits: Vec<Bit>,
    /// The scalar alternatives in code order, padded to a power of two; none
    /// for a set-membership bit.
    pub choices: Option<Vec<Key>>,
}

/// Exact counts of a reachable set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    /// Distinct states, one per symmetry orbit under `SYMMETRY`.
    pub distinct: BigUint,
    /// Generated states, initial witnesses included.
    pub generated: BigUint,
}

/// A finished layered search, kept for the next revision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Complete {
    /// Every state reached, excluded emissions included.
    pub reached: Bdd,
    /// The breadth-first layers.
    pub layers: Vec<Bdd>,
    /// The counts reported.
    pub counts: Counts,
}

/// A finished refined search, kept for the next revision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refined {
    /// The admitted states reached.
    pub reached: Bdd,
    /// The depth reported.
    pub depth: usize,
    /// The counts reported.
    pub counts: Counts,
}

/// One bound model: the fields of the Python engine's `SourceModel`.
#[derive(Clone, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "the flags are the Python model's attributes, one for one"
)]
pub struct Model {
    /// The document, as the dialect bound it (a dialect may drop the
    /// symmetry or select one invariant).
    pub doc: SymbolicInput,
    /// The number of state bits allocated: bit `i` is `b<i>`.
    pub width: u32,
    /// The ordering group of each bit.
    pub groups: Vec<i64>,
    /// Every layout field.
    pub layout: OrderedMap<Path, Leaf>,
    /// The value of each declared constant
    /// ([`dialect::constant`](crate::dialect::constant)). `None` is a
    /// constant an orbit proof leaves unassigned.
    pub constants: Vec<Option<Value>>,
    /// Definitions the configuration replaces by a value.
    pub overrides: OrderedMap<DefId, Value>,
    /// The state variables' names, by [`VarId`].
    pub names: Vec<String>,
    /// The current-state value of each variable over the layout.
    pub state: OrderedMap<VarId, Value>,
    /// The paths of record-valued fields of [`Model::state`] whose fields
    /// are not all scalars: a witness writes them as records.
    pub records: Vec<Path>,
    /// Whether `Init` or the layout is being read: state reads must come
    /// from the branch's assignments.
    pub reading_init: bool,
    /// Whether `e'` is being read: every state read is of the successor, as
    /// far as the conjuncts to its left have assigned it.
    pub priming: bool,
    /// How many reads of a stale binding (see [`Env::is_stale`]) have been
    /// made: a binding whose evaluation moved it is stale itself.
    pub stale_reads: u64,
    /// Whether counts are orbit counts.
    pub symmetry: bool,
    /// Whether wide set fields are narrowed to learned members.
    pub refining: bool,
    /// The full domain of each narrowed set field.
    pub whole_domains: OrderedMap<Path, Value>,
    /// Where an action emits a member outside a narrowed field, by member.
    pub missing: OrderedMap<Coord, Bdd>,
    /// Members `Init` needs outside a narrowed field.
    pub initial_missing: Vec<Coord>,
    /// The finite bound of each state variable.
    pub types: Types,
    /// Sources that emit an assignment outside the layout.
    pub invalid_sources: Bdd,
    /// The initial states.
    pub initial: Bdd,
    /// Enabled `Init` witnesses, before duplicate elimination.
    pub initial_generated: BigUint,
    /// The conjunction of the `CONSTRAINT`s.
    pub constraint: Bdd,
    /// The invariants, by configured name.
    pub properties: Vec<(String, Bdd)>,
    /// One entry per merged action witness: its guard and effect.
    pub action_effects: Vec<(Bdd, Effect)>,
    /// The multiset of `action_effects`.
    pub effects: OrderedMap<(Bdd, Effect), u64>,
    /// Ablation: one partition per effect.
    pub single_partition: bool,
    /// Under index symmetry, the bits of each permuted atom in a common
    /// slot order.
    pub roles: Vec<Vec<Bit>>,
    /// The relation partitions of each effect, built on first use.
    pub effect_parts: Option<OrderedMap<Effect, Parts>>,
    /// The finished layered search, when there is one.
    pub complete: Option<Complete>,
    /// The finished refined search, when there is one.
    pub refined_result: Option<Refined>,
}

impl Model {
    /// A model of `doc` with nothing bound yet: no bits, false initial
    /// states, a true constraint.
    #[must_use]
    pub fn new(doc: SymbolicInput, manager: &Manager) -> Self {
        let names = doc
            .ir
            .vars()
            .iter()
            .map(|&decl| doc.ir.decl(decl).name.clone())
            .collect();
        Self {
            doc,
            width: 0,
            groups: Vec::new(),
            layout: OrderedMap::new(),
            constants: Vec::new(),
            overrides: OrderedMap::new(),
            names,
            state: OrderedMap::new(),
            reading_init: true,
            priming: false,
            stale_reads: 0,
            symmetry: false,
            refining: false,
            whole_domains: OrderedMap::new(),
            records: Vec::new(),
            missing: OrderedMap::new(),
            initial_missing: Vec::new(),
            types: OrderedMap::new(),
            invalid_sources: manager.constant(false),
            initial: manager.constant(false),
            initial_generated: BigUint::default(),
            constraint: manager.constant(true),
            properties: Vec::new(),
            action_effects: Vec::new(),
            effects: OrderedMap::new(),
            single_partition: false,
            roles: Vec::new(),
            effect_parts: None,
            complete: None,
            refined_result: None,
        }
    }

    /// The state bits in allocation order: the Python engine's `variables`.
    pub fn variables(&self) -> impl ExactSizeIterator<Item = Bit> + use<> {
        (0..self.width).map(Bit)
    }
}

/// A bound model and the dialect that bound it.
pub struct Bound {
    /// The model.
    pub model: Model,
    /// The dialect.
    pub dialect: Box<dyn Dialect>,
}

/// What an engine function works on. The Python engine's `self`.
pub struct Cx<'a> {
    /// The specification of the document being bound or checked.
    pub ir: &'a Ir,
    /// The session's manager.
    pub manager: &'a mut Manager,
    /// The model.
    pub model: &'a mut Model,
    /// The model's dialect. Call hooks through
    /// [`crate::dialect`]'s functions.
    pub dialect: &'a dyn Dialect,
    /// The session's limits.
    pub limits: &'a Limits,
    /// Where stage events go.
    pub probe: &'a mut dyn Probe,
    pub(crate) image_threads: usize,
    pub(crate) adaptive_layers: bool,
    depth: usize,
    /// What TLC has evaluated to TRUE before reaching the expression being
    /// evaluated: the conjuncts to its left, the enclosing `IF` condition,
    /// premise and binding. `None` is TRUE. A partial operator refuses only
    /// where its bad alternatives meet it ([`crate::ops::partial`]).
    pub context: Option<Bdd>,
    /// Whether the formula being evaluated is in action position, where
    /// TLC's `getNextStates` explores every disjunct: its disjunctions then
    /// do not narrow [`Cx::context`] ([`crate::branches::formula`]).
    pub action_formula: bool,
}

impl<'a> Cx<'a> {
    /// A context over the parts of a session and one of its models.
    pub fn new(
        ir: &'a Ir,
        manager: &'a mut Manager,
        model: &'a mut Model,
        dialect: &'a dyn Dialect,
        limits: &'a Limits,
        probe: &'a mut dyn Probe,
    ) -> Self {
        Self {
            ir,
            manager,
            model,
            dialect,
            limits,
            probe,
            image_threads: 1,
            adaptive_layers: false,
            depth: 0,
            context: None,
            action_formula: false,
        }
    }

    /// Runs `body` one nesting level deeper.
    ///
    /// # Errors
    ///
    /// A refusal when the nesting exceeds [`Limits::depth_limit`], or, off
    /// [`on_engine_stack`](crate::limits::on_engine_stack)'s thread, when it
    /// has used [`CALLER_STACK_BUDGET`](crate::limits::CALLER_STACK_BUDGET)
    /// of the stack; or `body`'s error.
    pub fn nested<T>(
        &mut self,
        body: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        if self.depth >= self.limits.depth_limit {
            return Err(Error::refusal("expression nesting exceeds the depth limit"));
        }
        let outermost = crate::limits::enter_stack()?;
        self.depth += 1;
        let result = body(self);
        self.depth -= 1;
        crate::limits::leave_stack(outermost);
        result
    }
}
