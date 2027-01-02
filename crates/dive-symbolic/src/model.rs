//! The state of one bound model and the context every engine function takes.
//!
//! The Python engine keeps everything on one object, `SourceModel`, and
//! specializes it by subclassing. The port splits that object in three:
//!
//! - [`Model`]: the data, field for field what `SourceModel` holds;
//! - [`Dialect`]: the methods a subclass overrides, as hooks;
//! - the functions of the other modules, which take a [`Cx`] that lends them
//!   the manager, the model, the dialect and the limits.
//!
//! A [`Bound`] is a model with the dialect that built it; a session keeps the
//! previous revision's `Bound` to reuse its layers.
//!
//! The file belongs to the scaffold. The spine slices (K1 to K6) settle the
//! field types as they fill the modules that read them; after K7 it changes
//! only by a PR of its own.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use dive_bdd::ImagePart;
use dive_ir::{DefId, ExprId, Ir, OpRef, Slot, StdOp, VarId};
use num_bigint::BigUint;

use crate::bdd::{Bdd, Bit, Manager};
use crate::branches::Unexpanded;
use crate::dialect::Dialect;
use crate::error::{Coord, Error};
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::ordered::OrderedMap;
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
    /// The operator arguments of the current frame and the frame that
    /// encloses it ([`Scope`]). Shared and absent for a frame with neither,
    /// so that an environment stays small on the action walk's stack.
    pub scope: Option<Rc<Scope>>,
    /// What `@` stands for inside an `EXCEPT` update ([`At`]), behind one
    /// pointer so that an environment stays small.
    pub at: Option<Rc<At>>,
    /// The expressions of the bindings whose values hold only outside a
    /// deeper `ENABLED` ([`Source`]); absent when there are none, behind one
    /// pointer for the same reason as `at`.
    sources: Option<Rc<OrderedMap<Slot, Source>>>,
    /// `LET` values read where they are used, by slot: a definition whose
    /// eager reading met a partial operator ([`Lazy`]). Boxed behind one
    /// pointer, so that the environments the walks keep on the stack stay
    /// small.
    pub lazy: Option<Rc<OrderedMap<Slot, Rc<Lazy>>>>,
    /// The bindings `e'` must not read ([`Stale`]); absent when there are
    /// none, behind one pointer for the same reason.
    stale: Option<Rc<Stale>>,
    /// A comparison argument has no TLA+ body or enclosing frame. Keep
    /// it apart from the user closures, shared across copies of the frame.
    comparisons: Option<Rc<OrderedMap<Slot, StdOp>>>,
    /// The recursive definition whose body this is the frame of, or a scope
    /// inside one. There a branch no state takes is not read, which ends the
    /// recursion.
    pub unrolling: Option<Unrolling>,
}

/// A definition that names itself, being read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unrolling {
    /// A `RECURSIVE` operator.
    Operator(DefId),
    /// A recursive function, by its `RecFcn` expression.
    Function(ExprId),
}

/// The value `@` stands for inside an `EXCEPT` update, and which update
/// bound it: each update read has its own number ([`Model::updates`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct At {
    /// The old value of the member the update replaces.
    pub value: Value,
    /// The update's number.
    pub update: u64,
}

/// What a frame binds besides values.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scope {
    /// Whether this is the frame of a `LET` operator or `LAMBDA` called
    /// under an update other than the one it was written in. TLC reads `@`
    /// in such a body as the caller's, where TLA+ reads the enclosing
    /// update's, so `@` read through this frame is refused
    /// ([`crate::eval::core::AT_HIDDEN`]).
    pub at_hidden: bool,
    /// The operators bound to the frame's operator parameters (`P` in
    /// `Op(P(_)) == P(1)`), by slot.
    pub operators: OrderedMap<Slot, Closure>,
    /// The frame a `LET` operator or `LAMBDA` was created in, which its
    /// body's names of enclosing frames (`up > 0`) read: `None` for the
    /// frame of a top-level definition.
    pub parent: Option<Rc<Env>>,
    /// The `LET` operators with parameters defined in this frame, each with
    /// the frame as it stood where it was defined: its earlier `LET`
    /// definitions, bound variables and `@`. A call of one encloses its
    /// frame in that snapshot, so its names are read lexically.
    pub closures: OrderedMap<DefId, Rc<Env>>,
}

/// The expression of an operator argument or `LET` value that reads the
/// successor, kept beside the value read when it was bound
/// ([`crate::eval::queries`]).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Source {
    /// The expression and the scope it stands in.
    lazy: Rc<Lazy>,
    /// The [`Model::query`] the value was read at.
    query: u32,
}

/// An operator as a value: a user definition with the frame it was created
/// in. A top-level definition has none; a `LET` operator has the frame of
/// its `LET` and a `LAMBDA` the frame of its use, so that the names it
/// captures are read where it was written, never where it is called.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Closure {
    /// The definition.
    pub def: DefId,
    /// The frame that encloses the definition's own frame.
    pub parent: Option<Rc<Env>>,
}

/// The bindings of an [`Env`] made outside `e'` that hold a value of the
/// current state: a primed expression reading one refuses
/// ([`crate::eval::core::STALE_PRIME`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Stale {
    /// Slots of eager and lazy `LET` values and operator arguments.
    slots: BTreeSet<Slot>,
    /// Whether `@` is one.
    at: bool,
}

impl Env {
    /// Whether no bound variable, operator argument or `LET` value is in
    /// scope, in this frame or an enclosing one.
    #[must_use]
    pub fn no_locals(&self) -> bool {
        self.locals.is_empty()
            && self.lazy.is_none()
            && self.scope.is_none()
            && self.comparisons.is_none()
    }

    /// Whether a binding in scope is an expression or an operator that is read
    /// where it is used, so that a name can read more than its level says.
    pub(crate) fn postpones(&self) -> bool {
        let mut frame = Some(self);
        while let Some(env) = frame {
            let scope = env.scope.as_deref();
            if env.lazy.is_some() || scope.is_some_and(|scope| !scope.operators.is_empty()) {
                return true;
            }
            frame = env.parent();
        }
        false
    }

    /// The frame that encloses this one.
    #[must_use]
    pub fn parent(&self) -> Option<&Env> {
        self.scope.as_deref()?.parent.as_deref()
    }

    /// The frame `up` frames out: this one for 0, `None` past the
    /// outermost one.
    #[must_use]
    pub fn frame(&self, up: u32) -> Option<&Env> {
        let mut frame = self;
        for _ in 0..up {
            frame = frame.parent()?;
        }
        Some(frame)
    }

    /// How many frames enclose this one: the IR's frame depth
    /// ([`dive_ir::Def::depth`]) of the definition it belongs to.
    #[must_use]
    pub fn depth(&self) -> u32 {
        let mut depth = 0;
        let mut frame = self;
        while let Some(parent) = frame.parent() {
            depth += 1;
            frame = parent;
        }
        depth
    }

    /// The operator bound to the operator parameter in `slot` of this frame.
    #[must_use]
    pub fn operator(&self, slot: Slot) -> Option<&Closure> {
        self.scope.as_deref()?.operators.get(&slot)
    }

    /// Resolves the operator at its use, including a parameter forwarded
    /// from an enclosing frame.
    pub(crate) fn comparison(&self, op: &OpRef) -> Option<StdOp> {
        match op {
            OpRef::Std(op) if crate::eval::numeric::comparison(*op) => Some(*op),
            OpRef::Param(local) => self
                .frame(local.up)?
                .comparisons
                .as_ref()?
                .get(&local.slot)
                .copied(),
            _ => None,
        }
    }

    pub(crate) fn bind_comparison(&mut self, slot: Slot, op: StdOp) {
        Rc::make_mut(self.comparisons.get_or_insert_with(Rc::default)).insert(slot, op);
    }

    /// Records that the `LET` operator `def` is defined here, enclosing
    /// the frame as it stands now.
    pub fn bind_closure(&mut self, def: DefId) {
        let snapshot = Rc::new(self.clone());
        let scope = Rc::make_mut(self.scope.get_or_insert_with(Rc::default));
        scope.closures.insert(def, snapshot);
    }

    /// The frame recorded for the `LET` operator `def` in this frame.
    #[must_use]
    pub fn closure(&self, def: DefId) -> Option<Rc<Env>> {
        self.scope.as_deref()?.closures.get(&def).cloned()
    }

    /// The update whose `@` an `@` here stands for in both TLA+ and TLC:
    /// `None` outside every update and past a frame where the two differ
    /// ([`Scope::at_hidden`]).
    #[must_use]
    pub fn at_update(&self) -> Option<u64> {
        let mut frame = self;
        loop {
            if let Some(at) = &frame.at {
                return Some(at.update);
            }
            if frame.at_hidden() {
                return None;
            }
            frame = frame.parent()?;
        }
    }

    /// Whether `@` read through this frame is refused ([`Scope::at_hidden`]).
    #[must_use]
    pub fn at_hidden(&self) -> bool {
        self.scope.as_ref().is_some_and(|scope| scope.at_hidden)
    }

    /// The lazy `LET` value of `slot`, if any.
    #[must_use]
    pub fn lazy(&self, slot: Slot) -> Option<Rc<Lazy>> {
        self.lazy.as_ref()?.get(&slot).cloned()
    }

    /// Binds `slot` to a lazy `LET` value.
    pub fn bind_lazy(&mut self, slot: Slot, lazy: Lazy) {
        Rc::make_mut(self.lazy.get_or_insert_with(Rc::default)).insert(slot, Rc::new(lazy));
    }

    /// Binds `slot` to a definition shared with other names of it.
    pub(crate) fn bind_shared(&mut self, slot: Slot, lazy: Rc<Lazy>) {
        Rc::make_mut(self.lazy.get_or_insert_with(Rc::default)).insert(slot, lazy);
    }

    /// Keeps the expression of the value in `slot`, read at `query`, for the
    /// uses inside a deeper `ENABLED`.
    pub fn bind_source(&mut self, slot: Slot, lazy: Lazy, query: u32) {
        let lazy = Rc::new(lazy);
        Rc::make_mut(self.sources.get_or_insert_with(Rc::default))
            .insert(slot, Source { lazy, query });
    }

    /// Whether `slot` holds a value that reads the successor.
    #[must_use]
    pub fn has_source(&self, slot: Slot) -> bool {
        self.sources
            .as_ref()
            .is_some_and(|sources| sources.contains_key(&slot))
    }

    /// The expression of `slot` where it has no value yet.
    #[must_use]
    pub fn unread(&self, slot: Slot) -> Option<&Lazy> {
        if self.locals.contains_key(&slot) {
            return None;
        }
        self.lazy.as_ref()?.get(&slot).map(Rc::as_ref)
    }

    /// The expression a use of `slot` at `query` reads: that of a lazy
    /// binding, or of one whose value was read outside this `ENABLED`.
    /// `None` where the value stands.
    #[must_use]
    pub fn deferred(&self, slot: Slot, query: u32) -> Option<Rc<Lazy>> {
        if self.locals.contains_key(&slot) {
            let source = self.sources.as_ref()?.get(&slot)?;
            return (source.query < query).then(|| Rc::clone(&source.lazy));
        }
        self.lazy(slot)
    }

    /// The expression `slot` was bound to, where it was kept.
    #[must_use]
    pub fn expression(&self, slot: Slot) -> Option<Rc<Lazy>> {
        if self.locals.contains_key(&slot) {
            let source = self.sources.as_ref()?.get(&slot)?;
            return Some(Rc::clone(&source.lazy));
        }
        self.lazy(slot)
    }

    /// Whether `slot` holds a value of the current state bound outside
    /// `e'`, which `e'` must not read.
    #[must_use]
    pub fn is_stale(&self, slot: Slot) -> bool {
        self.stale
            .as_ref()
            .is_some_and(|stale| stale.slots.contains(&slot))
    }

    /// This environment for a formula read in another state: each operator
    /// argument and `LET` value of the current state is its expression, read
    /// again where it is used, and so is every value not read yet, with what
    /// it names. `None` where an expression was not kept.
    #[must_use]
    pub fn moved(&self) -> Option<Env> {
        Moved::default().env(self)
    }

    /// Whether `@` was bound outside `e'`.
    #[must_use]
    pub fn at_stale(&self) -> bool {
        self.stale.as_ref().is_some_and(|stale| stale.at)
    }

    /// Records whether `slot` holds a value of the current state bound
    /// outside `e'`.
    pub fn mark_stale(&mut self, slot: Slot, stale: bool) {
        if stale != self.is_stale(slot) {
            self.edit_stale(|marks| {
                if stale {
                    marks.slots.insert(slot);
                } else {
                    marks.slots.remove(&slot);
                }
            });
        }
    }

    /// Binds `@` to `value` for update number `update`; `stale` when it is
    /// bound outside `e'`.
    pub fn set_at(&mut self, value: Value, update: u64, stale: bool) {
        self.at = Some(Rc::new(At { value, update }));
        if stale != self.at_stale() {
            self.edit_stale(|marks| marks.at = stale);
        }
    }

    fn edit_stale(&mut self, edit: impl FnOnce(&mut Stale)) {
        let marks = Rc::make_mut(self.stale.get_or_insert_with(Rc::default));
        edit(marks);
        if *marks == Stale::default() {
            self.stale = None;
        }
    }
}

/// The bindings of one [`Env::moved`], each converted once: the frames of a
/// chain of `LET` values share the ones before.
#[derive(Default)]
struct Moved {
    lazies: HashMap<*const Lazy, Rc<Lazy>>,
    frames: HashMap<*const Env, Rc<Env>>,
}

impl Moved {
    fn env(&mut self, env: &Env) -> Option<Env> {
        if env.at_stale() {
            return None;
        }
        let mut moved = env.clone();
        if let Some(lazies) = &env.lazy {
            let read = lazies
                .iter()
                .map(|(slot, lazy)| Some((*slot, self.lazy(lazy)?)))
                .collect::<Option<_>>()?;
            moved.lazy = Some(Rc::new(read));
        }
        if let Some(sources) = &env.sources {
            let mut kept = OrderedMap::new();
            for (&slot, source) in sources.iter() {
                let lazy = self.lazy(&source.lazy)?;
                if env.is_stale(slot) {
                    moved.locals.remove(&slot);
                    Rc::make_mut(moved.lazy.get_or_insert_with(Rc::default)).insert(slot, lazy);
                } else {
                    let query = source.query;
                    kept.insert(slot, Source { lazy, query });
                }
            }
            moved.sources = Some(Rc::new(kept));
        }
        let stale = env.stale.iter().flat_map(|stale| &stale.slots);
        if stale.clone().any(|slot| moved.locals.contains_key(slot)) {
            return None;
        }
        if let Some(scope) = &env.scope {
            let mut scope = Scope::clone(scope);
            scope.parent = self.parent(scope.parent.as_ref())?;
            for (_, closure) in scope.operators.iter_mut() {
                closure.parent = self.parent(closure.parent.as_ref())?;
            }
            for (_, frame) in scope.closures.iter_mut() {
                *frame = self.frame(frame)?;
            }
            moved.scope = Some(Rc::new(scope));
        }
        Some(moved)
    }

    /// The enclosing frame, if there is one; `None` when it cannot be moved.
    #[allow(
        clippy::option_option,
        reason = "a frame without a parent is not one that cannot be moved"
    )]
    fn parent(&mut self, frame: Option<&Rc<Env>>) -> Option<Option<Rc<Env>>> {
        frame.map_or(Some(None), |frame| self.frame(frame).map(Some))
    }

    fn frame(&mut self, frame: &Rc<Env>) -> Option<Rc<Env>> {
        if let Some(known) = self.frames.get(&Rc::as_ptr(frame)) {
            return Some(Rc::clone(known));
        }
        let moved = Rc::new(self.env(frame)?);
        self.frames.insert(Rc::as_ptr(frame), Rc::clone(&moved));
        Some(moved)
    }

    fn lazy(&mut self, lazy: &Rc<Lazy>) -> Option<Rc<Lazy>> {
        if let Some(known) = self.lazies.get(&Rc::as_ptr(lazy)) {
            return Some(Rc::clone(known));
        }
        let mut moved = Lazy::new(lazy.body, self.env(&lazy.env)?);
        moved.by_argument = lazy.by_argument;
        let moved = Rc::new(moved);
        self.lazies.insert(Rc::as_ptr(lazy), Rc::clone(&moved));
        Some(moved)
    }
}

/// A `LET` value definition read at each use, under that use's context, as
/// TLC reads it: its body and the scope where the `LET` stands.
#[derive(Clone, Debug)]
pub struct Lazy {
    /// The definition's body.
    pub body: ExprId,
    /// The scope the body is read in.
    pub env: Env,
    /// The readings so far, by use context, so that a chain of definitions
    /// that each use the one before is read once per context, not once per
    /// path through the chain.
    pub memo: RefCell<HashMap<ReadingKey, Vec<Forced>>>,
    /// How many times the body has been read; at most [`LAZY_READINGS`].
    pub readings: Cell<usize>,
    /// For a recursive function, the applications so far.
    pub(crate) calls: RefCell<HashMap<CallKey, Vec<FunctionCall>>>,
    /// Whether this is a function read where it is applied, argument by
    /// argument, though not recursive: one over a set that depends on the
    /// state has no finite table of values.
    pub(crate) by_argument: bool,
}

impl Lazy {
    /// `body` to be read in `env`, not read yet.
    #[must_use]
    pub fn new(body: ExprId, env: Env) -> Self {
        Self {
            body,
            env,
            memo: RefCell::default(),
            readings: Cell::default(),
            calls: RefCell::default(),
            by_argument: false,
        }
    }
}

/// The most contexts one lazy `LET` value is read under before the reading
/// is refused ([`LAZY_READINGS_REASON`]): a chain of definitions that each
/// split the next one's context doubles them at every level.
pub const LAZY_READINGS: usize = 1024;

/// The refusal past [`LAZY_READINGS`].
pub const LAZY_READINGS_REASON: &str = "a LET value read under too many contexts";

/// What a [`Lazy`] reading depends on besides the use's assignments:
/// [`Cx::context`], [`Model::choose_guard`], [`Model::deferring`],
/// [`Cx::action_formula`], [`Model::reading_init`] and [`Model::priming`].
pub type ReadingKey = (Option<Bdd>, Option<Bdd>, Option<Deferred>, bool, bool, bool);

/// What reading a recursive function's body depends on besides its argument,
/// the assignments and what its definition captured, which the [`Lazy`] that
/// keeps the readings owns.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct CallKey {
    /// What any lazy reading depends on.
    pub reading: ReadingKey,
    /// [`Model::query`].
    pub query: u32,
    /// [`Model::enumerating`].
    pub enumerating: bool,
    /// [`Model::reading_ahead`].
    pub reading_ahead: bool,
}

/// One application of a recursive function.
#[derive(Clone, Debug)]
pub(crate) struct FunctionCall {
    /// The argument.
    pub argument: Value,
    /// Whether the body read a binding that `e'` must not.
    pub stale: bool,
    /// The use's assignments.
    pub assigned: Assigned,
    /// The state it was read in, as in [`Forced::initial`].
    pub initial: Option<Assigned>,
    /// The value, or the reason it was refused for. A nesting refusal is not
    /// kept: a call made with fewer levels above it may end.
    pub value: Result<Value, String>,
    /// The partial operator states recorded while the body was read.
    pub recorded: Vec<Recorded>,
    /// Whether the body met a partial operator's failing alternative.
    pub met: bool,
}

impl PartialEq for Lazy {
    fn eq(&self, other: &Self) -> bool {
        self.body == other.body && self.env == other.env
    }
}

impl Eq for Lazy {}

/// One reading of a [`Lazy`] definition under one [`ReadingKey`]: the use's
/// assignments, its value, and the partial operator states it recorded,
/// replayed on a repeat.
#[derive(Clone, Debug)]
pub struct Forced {
    /// The use's assignments.
    pub assigned: Assigned,
    /// The state it was read in, inside an `ENABLED` of `Init`
    /// ([`Model::init_query`]) or after a `\cdot` ([`Model::moved`]).
    pub initial: Option<Assigned>,
    /// The value read.
    pub value: Value,
    /// Whether the reading read the current state ([`Model::stale_reads`]).
    pub current: bool,
    /// The partial operator states recorded while it was read.
    pub recorded: Vec<Recorded>,
}

/// A partial operator's failing states as one reading recorded them
/// ([`crate::ops::reached`]).
pub type Recorded = (Deferred, String, Bdd);

/// The partial operator states one [`Lazy`] reading recorded, joined by
/// table and reason, so that a reading that replays others' records keeps
/// one entry per reason.
pub type PartialLog = OrderedMap<(Deferred, String), Bdd>;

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

/// What the reading of a constant set depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reading {
    /// Nothing.
    Same,
    /// Whether the set is enumerated: how a set operation enumerates is
    /// worked out only then.
    ByMode,
}

/// The codes of a layout that stand for a value.
#[derive(Clone, Debug)]
pub(crate) struct Legal {
    /// The fields these are the codes of.
    pub fields: Vec<(Vec<Bit>, usize)>,
    /// The states in which every field takes such a code.
    pub states: Bdd,
    /// The steps between two of them, once read.
    pub steps: Option<Bdd>,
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
    /// The legal codes of the layout, once read
    /// ([`crate::branches::legal_codes`]).
    pub(crate) legal: Option<Legal>,
    /// The value of each declared constant
    /// ([`dialect::constant`](crate::dialect::constant)). `None` is a
    /// constant an orbit proof leaves unassigned.
    pub constants: Vec<Option<Value>>,
    /// Definitions the configuration replaces by a value.
    pub overrides: OrderedMap<DefId, Value>,
    /// Whether each definition read so far denotes a constant
    /// ([`crate::eval::core::def`]): `None` when it has to be read each time.
    pub(crate) constant_defs: HashMap<DefId, Option<Reading>>,
    /// The sets such definitions denote, once read; the flag is whether the
    /// reading was one that works out how a set operation enumerates.
    pub(crate) constant_sets: HashMap<(DefId, bool), Value>,
    /// The slices last read of large sequences.
    pub(crate) slices: crate::eval::sequences::Slices,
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
    /// Whether an `ENABLED` of `Init` is being read. [`Model::state`] then
    /// holds what the branch of `Init` has assigned, and changes with it, so
    /// no value read from it may be kept for another branch.
    pub init_query: bool,
    /// Whether the second action of `A \cdot B` is being read: [`Model::state`]
    /// then holds the intermediate state, one for each witness of `A`.
    pub moved: bool,
    /// Whether the set of `x' \in S` is being read, whose members the action
    /// enumerates one by one, as `Init` does.
    pub enumerating: bool,
    /// Whether `e'` is being read: every state read is of the successor, as
    /// far as the conjuncts to its left have assigned it.
    pub priming: bool,
    /// How many `ENABLED` enclose the expression being read.
    pub query: u32,
    /// How many equal witnesses the one being emitted stands for, in an
    /// action walk that counts them. `None` in a walk that takes every
    /// witness as one: it is given equal ones one by one.
    pub(crate) multiplicity: Option<u64>,
    /// Whether the specification contains `ENABLED`.
    pub has_queries: bool,
    /// The definitions whose value can depend on the successor, in a
    /// specification with `ENABLED`
    /// ([`crate::eval::queries::successor_definitions`]).
    pub successor_definitions: HashSet<DefId>,
    /// Whether the specification contains `\cdot`.
    pub has_compositions: bool,
    /// Whether `e'` or `UNCHANGED e` can name an operator argument or `LET`
    /// value bound outside it ([`crate::eval::queries::names_successor`]).
    pub primes_bindings: bool,
    /// Whether the value of a binding is being read before its use
    /// ([`crate::eval::comprehension::read_or_defer`]).
    pub reading_ahead: bool,
    /// Whether the reading in progress is repeated another way when it meets
    /// a partial operator ([`crate::eval::comprehension::Checkpoint`]).
    pub(crate) repeatable: bool,
    /// Whether a recursive call that no state reads is being read for its kind
    /// ([`crate::eval::families::recursion`]).
    pub(crate) reading_unread: bool,
    /// How many reads of the current state have been made, directly or by a
    /// stale binding ([`Env::is_stale`]): a binding whose reading moved it
    /// holds a current-state value.
    pub stale_reads: u64,
    /// How many `EXCEPT` updates have been read: the number of the next
    /// one's `@` binding ([`Env::at_update`]).
    pub updates: u64,
    /// While the right side of an assignment `x' = e` (`x = e` in `Init`)
    /// is read, its path condition: the states in which Core evaluates it.
    /// `None` elsewhere, where every state counts.
    pub choose_guard: Option<Bdd>,
    /// Whether counts are orbit counts.
    pub symmetry: bool,
    /// Whether wide set fields are narrowed to learned members.
    pub refining: bool,
    /// Whether an action's assignment outside the layout records its
    /// sources in `invalid_sources` rather than refusing the bind: the
    /// search refuses later, only when a reached state is one of them.
    pub defer_escapes: bool,
    /// The configured invariant chosen as the layout when none was named
    /// and no `TypeInvariant` is configured ([`layout::layout_types`]).
    ///
    /// [`layout::layout_types`]: crate::layout::layout_types
    pub layout_name: Option<String>,
    /// The inferred layout grew after an escaping assignment. Set member
    /// positions can now span kinds that never meet in a reached value.
    pub(crate) grown_layout: bool,
    /// The full domain of each narrowed set field.
    pub whole_domains: OrderedMap<Path, Value>,
    /// Where an action emits a member outside a narrowed field, by member.
    pub missing: OrderedMap<Coord, Bdd>,
    /// Unions of the sources of `missing`, pairwise from its values up to
    /// one, built by the search.
    pub(crate) missing_unions: Vec<Vec<Bdd>>,
    /// Members `Init` needs outside a narrowed field.
    pub initial_missing: Vec<Coord>,
    /// The finite bound of each state variable.
    pub types: Types,
    /// Sources that emit an assignment outside the layout, added by
    /// [`Model::add_invalid`]. Private, with `escaped_sources`, so that
    /// every reader sees both.
    invalid_sources: Bdd,
    /// More such sources, as separate terms: the states where a guard and a
    /// predicate hold. Their union, and even a guard joined with its
    /// predicate, can be far larger than any layer they are
    /// tested against, so neither is built ([`Model::leaves_layout`]). A term
    /// may hold in no state at all, or in states with a spare bit pattern,
    /// which no layer holds.
    escaped_sources: Escaped,
    /// Whether an encoding only compares a step with the graph's edges: its
    /// escapes exclude the step and never grow the layout.
    pub(crate) comparing: bool,
    /// Which formula is being read for a dialect that checks partial
    /// operators against the states it reaches
    /// ([`Dialect::defers_partials`]): `None` elsewhere, where a partial
    /// operator that can fail refuses at once ([`crate::ops::reached`]).
    pub deferring: Option<Deferred>,
    /// The current states in which an action reaches a partial operator's
    /// failing alternative, by refusal: each admitted reached state is
    /// checked against them before it takes a step.
    pub action_partials: OrderedMap<String, Bdd>,
    /// The states in which a constraint or an invariant reaches a partial
    /// operator's failing alternative, by refusal: each reached state is
    /// checked against them before its invariants are.
    pub invariant_partials: OrderedMap<String, Bdd>,
    /// Those of [`Model::invariant_partials`] that a constraint reaches.
    pub constraint_partials: OrderedMap<String, Bdd>,
    /// [`Model::invariant_partials`] without those of a `VIEW`, when the
    /// model has one to check: TLC evaluates it only on the states it
    /// fingerprints, so not on one a constraint excludes.
    pub unviewed_partials: Option<OrderedMap<String, Bdd>>,
    /// Where each conjunct holds of an invariant with several entries in
    /// [`Model::properties`], by name, for the proof of a permutation of
    /// model values.
    pub(crate) conjuncts: Vec<(String, Vec<Bdd>)>,
    /// The failing states of the invariants kept as their conjuncts
    /// ([`Plan::conjuncts`](crate::allocate::Plan::conjuncts)), in the order
    /// of [`Model::properties`]. Only a packed search reads them.
    pub(crate) ordered_partials: Vec<OrderedPartial>,
    /// How many times a partial operator's failing alternative was met
    /// ([`crate::ops::reached`]), refused or recorded: a `LET` value whose
    /// eager reading moves it is read where it is used instead.
    pub partials_met: u64,
    /// Whether a configured invariant supplies a record layout eligible
    /// for whole-value search. The normal assignment rules still apply.
    pub record_layout: bool,
    /// Whether an equality in Init tested a previously assigned variable.
    /// Preserve the whole-values predicate format where that layout applies.
    pub(crate) repeated_init: bool,
    /// The choices of the `Init` branch being walked that stand for a whole
    /// set of values.
    pub(crate) unexpanded: Unexpanded,
    /// Whether `Init` is walked with every choice left unexpanded.
    pub(crate) init_open: bool,
    /// One log per [`Lazy`] reading in progress, innermost last: the
    /// partial operator states recorded inside it, joined by reason, which a
    /// repeat of the reading replays.
    pub partial_logs: Vec<PartialLog>,
    /// The initial states.
    pub initial: Bdd,
    /// Enabled `Init` witnesses, before duplicate elimination.
    pub initial_generated: BigUint,
    /// The conjunction of the `CONSTRAINT`s.
    pub constraint: Bdd,
    /// The invariants, by configured name. Under
    /// [`Plan::conjuncts`](crate::allocate::Plan::conjuncts) a large one has
    /// an entry for each group of its conjuncts.
    pub properties: Vec<(String, Bdd)>,
    /// One entry per merged action witness: its guard and effect.
    pub action_effects: Vec<(Bdd, Effect)>,
    /// The steps an `ACTION_CONSTRAINT` rejects: the guard of each with its
    /// effect. `action_effects` holds the others.
    pub excluded_effects: Vec<(Bdd, Effect)>,
    /// The predicates every initial state satisfies, by property name.
    pub init_properties: Vec<(String, Bdd)>,
    /// The steps that break an action property.
    pub step_violations: Vec<crate::step_box::Violating>,
    /// The multiset of `action_effects`.
    pub effects: OrderedMap<(Bdd, Effect), u64>,
    /// The action witnesses before they are merged, until the permutations of
    /// a model that permutes values are proved.
    pub(crate) witnesses: Option<Witnesses>,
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
        let has_queries = doc
            .ir
            .nodes()
            .iter()
            .any(|node| matches!(node.expr, dive_ir::Expr::Enabled(_)));
        let successor_definitions = if has_queries {
            crate::eval::queries::successor_definitions(&doc.ir)
        } else {
            HashSet::new()
        };
        let contains = |wanted: fn(&dive_ir::Expr) -> bool| {
            doc.ir.nodes().iter().any(|node| wanted(&node.expr))
        };
        let has_queries = contains(|expr| matches!(expr, dive_ir::Expr::Enabled(_)));
        let has_compositions = contains(|expr| matches!(expr, dive_ir::Expr::Cdot(..)));
        let primes_bindings = crate::eval::queries::names_successor(&doc.ir);
        Self {
            doc,
            width: 0,
            groups: Vec::new(),
            layout: OrderedMap::new(),
            legal: None,
            constants: Vec::new(),
            overrides: OrderedMap::new(),
            constant_defs: HashMap::new(),
            constant_sets: HashMap::new(),
            slices: crate::eval::sequences::Slices::default(),
            names,
            state: OrderedMap::new(),
            reading_init: true,
            init_query: false,
            moved: false,
            enumerating: false,
            priming: false,
            query: 0,
            multiplicity: None,
            has_queries,
            successor_definitions,
            has_compositions,
            primes_bindings,
            reading_ahead: false,
            repeatable: false,
            reading_unread: false,
            stale_reads: 0,
            updates: 0,
            choose_guard: None,
            symmetry: false,
            refining: false,
            defer_escapes: false,
            layout_name: None,
            whole_domains: OrderedMap::new(),
            records: Vec::new(),
            missing: OrderedMap::new(),
            grown_layout: false,
            missing_unions: Vec::new(),
            initial_missing: Vec::new(),
            types: OrderedMap::new(),
            invalid_sources: manager.constant(false),
            escaped_sources: Escaped::new(),
            comparing: false,
            deferring: None,
            action_partials: OrderedMap::new(),
            invariant_partials: OrderedMap::new(),
            conjuncts: Vec::new(),
            ordered_partials: Vec::new(),
            constraint_partials: OrderedMap::new(),
            unviewed_partials: None,
            partials_met: 0,
            record_layout: false,
            repeated_init: false,
            unexpanded: Unexpanded::default(),
            init_open: false,
            partial_logs: Vec::new(),
            initial: manager.constant(false),
            initial_generated: BigUint::default(),
            constraint: manager.constant(true),
            properties: Vec::new(),
            action_effects: Vec::new(),
            excluded_effects: Vec::new(),
            init_properties: Vec::new(),
            step_violations: Vec::new(),
            effects: OrderedMap::new(),
            witnesses: None,
            single_partition: false,
            roles: Vec::new(),
            effect_parts: None,
            complete: None,
            refined_result: None,
        }
    }

    /// Refuses the first recorded invariant partial operator, in the order
    /// its reason was first recorded, that fails in one of `states`: TLC
    /// evaluates the invariants there and stops with an evaluation error,
    /// which no route reports as a verdict.
    ///
    /// # Errors
    ///
    /// The partial operator's refusal; a stop.
    pub fn check_invariant_partials(
        &self,
        manager: &mut Manager,
        states: &Bdd,
    ) -> Result<(), Error> {
        refuse_met(manager, states, &self.invariant_partials)
    }

    /// Refuses the first recorded constraint partial operator that fails in
    /// one of `states`: for a walk, which checks the invariants of only the
    /// states it samples, while TLC reads the constraints of every one.
    ///
    /// # Errors
    ///
    /// The partial operator's refusal; a stop.
    pub fn check_constraint_partials(
        &self,
        manager: &mut Manager,
        states: &Bdd,
    ) -> Result<(), Error> {
        refuse_met(manager, states, &self.constraint_partials)
    }

    /// [`Model::check_invariant_partials`] on `states`, leaving the `VIEW`'s
    /// out: for states TLC does not fingerprint.
    ///
    /// # Errors
    ///
    /// The partial operator's refusal; a stop.
    pub fn check_unviewed_partials(
        &self,
        manager: &mut Manager,
        states: &Bdd,
    ) -> Result<(), Error> {
        let partials = self
            .unviewed_partials
            .as_ref()
            .unwrap_or(&self.invariant_partials);
        refuse_met(manager, states, partials)
    }

    /// The invariant partials of reached `states`, the `VIEW`'s on the
    /// `admitted` ones only.
    ///
    /// # Errors
    ///
    /// The partial operator's refusal; a stop.
    pub fn check_state_partials(
        &self,
        manager: &mut Manager,
        states: &Bdd,
        admitted: &Bdd,
    ) -> Result<(), Error> {
        self.check_unviewed_partials(manager, states)?;
        if self.unviewed_partials.is_some() {
            self.check_invariant_partials(manager, admitted)?;
        }
        Ok(())
    }

    /// Joins `sources` into the invalid sources.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn add_invalid(&mut self, manager: &mut Manager, sources: &Bdd) -> Result<(), Error> {
        self.invalid_sources = manager.or(&self.invalid_sources, sources)?;
        Ok(())
    }

    /// Puts `sources` in place of the invalid sources and returns what was
    /// there: for an encoding whose escapes the caller reads by itself.
    pub(crate) fn swap_invalid(&mut self, sources: Bdd) -> Bdd {
        std::mem::replace(&mut self.invalid_sources, sources)
    }

    /// [`Model::swap_invalid`] for the terms an inferred layout keeps apart.
    pub(crate) fn swap_escaped(&mut self, sources: Escaped) -> Escaped {
        std::mem::replace(&mut self.escaped_sources, sources)
    }

    /// Whether any invalid source is recorded. A term kept as a guard and a
    /// predicate counts without a test whether the two ever hold together,
    /// which [`Model::leaves_layout`] decides for a set of states.
    #[must_use]
    pub fn has_invalid(&self, manager: &Manager) -> bool {
        !manager.is_false(&self.invalid_sources) || !self.escaped_sources.is_empty()
    }

    /// The invalid sources as one set, the separate terms included. A search
    /// that only tests states against them uses [`Model::leaves_layout`],
    /// which never builds it.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn invalid_union(&self, manager: &mut Manager) -> Result<Bdd, Error> {
        let mut union = self.invalid_sources.clone();
        for (guard, predicate) in &self.escaped_sources {
            let sources = manager.and(guard, predicate)?;
            union = manager.or(&union, &sources)?;
        }
        Ok(union)
    }

    /// The terms of [`Model::invalid_union`]: the states where a guard and a
    /// predicate hold. Joined, they can need far more nodes than apart.
    pub(crate) fn invalid_terms(&self, manager: &Manager) -> Escaped {
        let sources = &self.invalid_sources;
        let whole = (!manager.is_false(sources)).then(|| (manager.constant(true), sources.clone()));
        whole
            .into_iter()
            .chain(self.escaped_sources.iter().cloned())
            .collect()
    }

    /// Whether `other` records the same invalid sources.
    #[must_use]
    pub fn same_invalid(&self, other: &Self) -> bool {
        self.invalid_sources == other.invalid_sources
            && self.escaped_sources == other.escaped_sources
    }

    /// Keeps `sources` as one more term of the invalid sources.
    pub fn record_escaped(&mut self, manager: &Manager, sources: Bdd) {
        if !manager.is_false(&sources) {
            self.keep_outside((manager.constant(true), sources));
        }
    }

    /// Keeps the states where `guard` and `outside` both hold as one more
    /// term of the invalid sources, as [`paired`] has them.
    ///
    /// # Errors
    ///
    /// A stop.
    pub(crate) fn record_outside(
        &mut self,
        manager: &mut Manager,
        guard: &Bdd,
        outside: &Bdd,
    ) -> Result<(), Error> {
        if let Some(term) = paired(manager, guard, outside)? {
            self.keep_outside(term);
        }
        Ok(())
    }

    fn keep_outside(&mut self, term: (Bdd, Bdd)) {
        if !self.escaped_sources.contains(&term) {
            self.escaped_sources.push(term);
        }
    }

    /// Whether one of `admitted` emits an assignment outside the layout.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn leaves_layout(&self, manager: &mut Manager, admitted: &Bdd) -> Result<bool, Error> {
        let emitted = manager.and(admitted, &self.invalid_sources)?;
        if !manager.is_false(&emitted) {
            return Ok(true);
        }
        // The terms of one guard mostly follow each other.
        let mut last: Option<(&Bdd, Bdd)> = None;
        for (guard, predicate) in &self.escaped_sources {
            let taken = match last {
                Some((known, taken)) if known == guard => taken,
                _ => manager.and(admitted, guard)?,
            };
            let emitted = manager.and(&taken, predicate)?;
            if !manager.is_false(&emitted) {
                return Ok(true);
            }
            last = Some((guard, taken));
        }
        Ok(false)
    }

    /// Refuses the first recorded action partial operator that fails in one
    /// of `admitted`, the states whose actions TLC evaluates.
    ///
    /// # Errors
    ///
    /// The partial operator's refusal; a stop.
    pub fn check_action_partials(
        &self,
        manager: &mut Manager,
        admitted: &Bdd,
    ) -> Result<(), Error> {
        refuse_met(manager, admitted, &self.action_partials)
    }

    /// [`Model::check_invariant_partials`] on `states`, then
    /// [`Model::check_action_partials`] on `admitted`.
    ///
    /// # Errors
    ///
    /// The partial operator's refusal; a stop.
    pub fn check_partials(
        &self,
        manager: &mut Manager,
        states: &Bdd,
        admitted: &Bdd,
    ) -> Result<(), Error> {
        self.check_invariant_partials(manager, states)?;
        self.check_action_partials(manager, admitted)
    }

    /// Whether no partial operator is recorded: every bound read was
    /// defined wherever it could be evaluated.
    #[must_use]
    pub fn no_partials(&self, manager: &Manager) -> bool {
        self.invariant_partials
            .values()
            .chain(self.action_partials.values())
            .chain(self.ordered_partials.iter().map(|partial| &partial.bad))
            .all(|bad| manager.is_false(bad))
    }

    /// Whether `states` meet a recorded invariant partial operator: the
    /// states the refusal of [`Model::check_invariant_partials`] covers.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn meets_invariant_partials(
        &self,
        manager: &mut Manager,
        states: &Bdd,
    ) -> Result<bool, Error> {
        for bad in self.invariant_partials.values() {
            let met = manager.and(states, bad)?;
            if !manager.is_false(&met) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Refuses `<route> with a partial operator that can fail: <reason>`
    /// for the first recorded partial operator, the invariants' first: for
    /// a route that cannot check them against the states it reaches.
    ///
    /// # Errors
    ///
    /// That refusal.
    pub fn require_no_partials(&self, manager: &Manager, route: &str) -> Result<(), Error> {
        let mut recorded = self
            .invariant_partials
            .iter()
            .chain(
                self.ordered_partials
                    .iter()
                    .map(|one| (&one.reason, &one.bad)),
            )
            .chain(self.action_partials.iter());
        let Some((reason, _)) = recorded.find(|(_, bad)| !manager.is_false(bad)) else {
            return Ok(());
        };
        Err(Error::refusal(format!(
            "{route} with a partial operator that can fail: {reason}"
        )))
    }

    /// The states that break each action property by one of their steps, and
    /// the states where each initial predicate of a property holds. Where the
    /// symmetry preserves them, one state of an orbit answers for all.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn property_states(&self, manager: &mut Manager) -> Result<Vec<Bdd>, Error> {
        let mut breaking: OrderedMap<usize, Bdd> = OrderedMap::new();
        for step in &self.step_violations {
            let states = match breaking.get(&step.property) {
                Some(earlier) => manager.or(earlier, &step.guard)?,
                None => step.guard.clone(),
            };
            breaking.insert(step.property, states);
        }
        Ok(breaking
            .values()
            .chain(self.init_properties.iter().map(|(_, holds)| holds))
            .cloned()
            .collect())
    }

    /// The state bits in allocation order: the Python engine's `variables`.
    pub fn variables(&self) -> impl ExactSizeIterator<Item = Bit> + use<> {
        (0..self.width).map(Bit)
    }
}

/// Guards, each with a predicate: the states where both hold.
pub(crate) type Escaped = Vec<(Bdd, Bdd)>;

/// The most nodes of each of the two diagrams that [`paired`] joins.
const SMALL: usize = 1 << 10;

/// The states where `guard` and `outside` both hold, as a guard and a
/// predicate, or nothing where that is seen to be no state. Two small ones
/// are joined, under the guard `TRUE`, unless they take fewer nodes apart:
/// most joins are empty or small, and every layer and row is tested against
/// each. The join of two large ones can be far larger than both.
pub(crate) fn paired(
    manager: &mut Manager,
    guard: &Bdd,
    outside: &Bdd,
) -> Result<Option<(Bdd, Bdd)>, Error> {
    if manager.is_false(guard) || manager.is_false(outside) {
        return Ok(None);
    }
    let apart = Ok(Some((guard.clone(), outside.clone())));
    let Some(size) = manager.dag_size_within(guard, SMALL)? else {
        return apart;
    };
    let Some(other) = manager.dag_size_within(outside, SMALL)? else {
        return apart;
    };
    let both = manager.and(guard, outside)?;
    if manager.is_false(&both) {
        return Ok(None);
    }
    if manager
        .dag_size_within(&both, size.saturating_add(other))?
        .is_none()
    {
        return apart;
    }
    Ok(Some((manager.constant(true), both)))
}

/// The action witnesses of each effect: their guards, each with how many
/// share it.
pub(crate) type Witnesses = OrderedMap<Effect, OrderedMap<Bdd, u64>>;

/// Refuses the first reason of `partials` whose states meet `states`.
fn refuse_met(
    manager: &mut Manager,
    states: &Bdd,
    partials: &OrderedMap<String, Bdd>,
) -> Result<(), Error> {
    for (reason, bad) in partials.iter() {
        let met = manager.and(states, bad)?;
        if !manager.is_false(&met) {
            return Err(Error::refusal(reason.clone()));
        }
    }
    Ok(())
}

/// The states in which reading one conjunct of an invariant fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct OrderedPartial {
    /// How many of [`Model::properties`] TLC reads first. It reads this
    /// conjunct only where they hold.
    pub after: usize,
    /// The refusal.
    pub reason: String,
    /// The states.
    pub bad: Bdd,
}

/// The formula whose partial operators are being recorded
/// ([`Model::deferring`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Deferred {
    /// The invariants.
    Invariants,
    /// `Next`.
    Actions,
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
    pub(crate) image_threads: usize,
    pub(crate) adaptive_layers: bool,
    /// The layers a refinement pass starts from, and on [`Error::Grow`] the
    /// ones it leaves for the next.
    pub(crate) resume: Option<crate::refine::Resume>,
    /// Whether this pass started from those layers.
    pub(crate) resumed: bool,
    depth: usize,
    /// How many expressions a refusal has left, including those the engine
    /// recovered from ([`Cx::reading`]).
    refusals: u64,
    /// What TLC has evaluated to TRUE before reaching the expression being
    /// evaluated: the conjuncts to its left, the enclosing `IF` condition,
    /// premise and binding. `None` is TRUE. A partial operator refuses only
    /// where its bad alternatives meet it ([`crate::ops::partial`]).
    pub context: Option<Bdd>,
    /// Whether the formula being evaluated is in action position, where
    /// TLC's `getNextStates` explores every disjunct and every element of an
    /// `\E`: neither then narrows [`Cx::context`] ([`crate::branches::formula`]).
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
    ) -> Self {
        Self {
            ir,
            manager,
            model,
            dialect,
            limits,
            image_threads: 1,
            adaptive_layers: false,
            resume: None,
            resumed: false,
            depth: 0,
            refusals: 0,
            context: None,
            action_formula: false,
        }
    }

    /// Runs `body`, which reads `expr`, and tells the dialect when a refusal
    /// leaves it ([`Dialect::left_by`]).
    ///
    /// # Errors
    ///
    /// Whatever `body` returns.
    pub(crate) fn reading<T>(
        &mut self,
        expr: ExprId,
        body: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let before = self.refusals;
        let result = body(self);
        if let Err(error) = &result
            && error.is_unsupported()
        {
            self.dialect
                .left_by(self, expr, error, self.refusals != before);
            self.refusals += 1;
        }
        result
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
