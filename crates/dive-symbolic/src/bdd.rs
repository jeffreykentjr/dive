//! The decision-diagram manager of one session.
//!
//! A session has one [`Manager`]. Every state bit `b<i>` and its next-state
//! twin `b<i>_next` are declared when the manager is created, interleaved, so
//! each revision of a session sees the same variable order and handles from
//! different revisions compare exactly. That is what multi-revision reuse
//! rests on. Declaring a variable costs a name and nothing else, so a small
//! model pays nothing for the [`PAIRS`] it does not use.
//!
//! The manager wraps a [`dive_bdd::NativeManager`] and offers the operations
//! the Python engine calls on `dd.cudd.BDD`, each fallible: a node budget or
//! a cancellation from the session's [`Limits`] comes back as
//! [`Error::Stopped`], never as a panic or a partial result.
//!
//! | Python | here |
//! | --- | --- |
//! | `b.true`, `b.false`, `u == v` | [`constant`](Manager::constant), [`is_true`](Manager::is_true), [`is_false`](Manager::is_false), `==` |
//! | `b.declare`, `b.configure(reordering=False)`, `b.vars` | [`new`](Manager::new), [`with_bits`](Manager::with_bits), [`pairs`](Manager::pairs) |
//! | `b.var(name)`, `b.var(name + "_next")` | [`current`](Manager::current), [`next`](Manager::next) |
//! | `~u`, `u & v`, `u \| v`, `u ^ v`, `u.equiv(v)`, `b.ite` | [`not`](Manager::not), [`and`](Manager::and), [`or`](Manager::or), [`xor`](Manager::xor), [`equiv`](Manager::equiv), [`ite`](Manager::ite) |
//! | `b.exist(names, u)`, `cudd.and_exists(u, v, names)` | [`exist`](Manager::exist), [`and_exists`](Manager::and_exists) |
//! | `b.let({name: name}, u)` | [`rename`](Manager::rename), [`prime`](Manager::prime), [`unprime`](Manager::unprime) |
//! | `b.let({name: function}, u)` | [`compose`](Manager::compose) |
//! | `b.let({name: bool}, u)` | [`restrict`](Manager::restrict) |
//! | `b.cube({name: bool})` | [`cube`](Manager::cube) |
//! | `b.pick(u, care_vars=...)`, `b.pick_iter` | [`pick`](Manager::pick), [`pick_iter`](Manager::pick_iter) |
//! | `b.count(u, n)` | [`sat_count`](Manager::sat_count), [`count`](crate::count) |
//! | `u.support`, `u.dag_size`, `b.level_of_var` | [`support`](Manager::support), [`dag_size`](Manager::dag_size), [`Var::index`] |
//! | `u.var`, `u.low`, `u.high`, `u.negated` | [`node`](Manager::node), [`name`](Manager::name), [`is_complemented`](Manager::is_complemented) |
//! | `FiniteRelation` helpers | [`conjunction`](Manager::conjunction), [`any`](Manager::any), [`encoding`](Manager::encoding), [`domain`](Manager::domain), [`assignment`](Manager::assignment) |
//! | `b.let(rename, cudd.and_exists(...))` per partition | [`image`](Manager::image) |
//!
//! Ported from `scripts/symbolic/finite_relation.py` and the manager handling
//! of `scripts/symbolic/engine.py`.

use std::fmt;

use dive_bdd::{
    Assignment, BddError, BddManager, BddNode, ImageAction, ImagePart, NativeBdd, NativeManager,
    Stats, Var,
};
use num_bigint::BigUint;

use crate::error::{Error, StopReason};
use crate::limits::{CancelHook, Limits, Work};

/// The bit pairs a session's manager declares: the largest layout any mode
/// admits (direct induction, 2048 state bits; search admits 512).
pub const PAIRS: u32 = 2048;

/// A Boolean function over the state bits of a session.
pub type Bdd = NativeBdd;

/// One state bit: position `i` in the model's `variables`, named `b<i>` by
/// the Python engine.
///
/// ```
/// use dive_symbolic::bdd::Bit;
///
/// assert_eq!(Bit(3).current().index(), 6);
/// assert_eq!(Bit(3).next().index(), 7);
/// assert_eq!(Bit::of(Bit(3).next()), (Bit(3), true));
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bit(pub u32);

impl Bit {
    /// The manager variable that holds this bit in the current state. A bit
    /// beyond any manager's range maps to a variable no manager declares.
    #[must_use]
    pub const fn current(self) -> Var {
        Var::new(self.0.saturating_mul(2))
    }

    /// The manager variable that holds this bit in the next state.
    #[must_use]
    pub const fn next(self) -> Var {
        Var::new(self.0.saturating_mul(2).saturating_add(1))
    }

    /// The bit `var` holds, and whether `var` is its next-state twin.
    #[must_use]
    pub const fn of(var: Var) -> (Self, bool) {
        (Self(var.index() / 2), var.index() % 2 == 1)
    }
}

/// The values `assignment` gives the variables of `care`, in that order.
/// The assignment is sorted by variable and has every care variable.
fn point(care: &[Var], assignment: &Assignment) -> Result<Vec<bool>, Error> {
    care.iter()
        .map(|var| {
            assignment
                .binary_search_by_key(var, |&(assigned, _)| assigned)
                .map(|at| assignment[at].1)
                .map_err(|_| Error::Bug("a picked state misses a care bit".to_owned()))
        })
        .collect()
}

/// The manager of one session.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::{Error, Limits};
///
/// # fn main() -> Result<(), Error> {
/// let mut m = Manager::new(&Limits::default())?;
/// let (x, y) = (m.current(Bit(0))?, m.current(Bit(1))?);
/// let both = m.and(&x, &y)?;
/// assert_eq!(m.conjunction([&x, &y])?, both);
/// assert_eq!(m.sat_count(&both, &[Bit(0), Bit(1), Bit(2)])?, 2u8.into());
/// assert_eq!(m.name(Bit(1).next()), Some("b1_next"));
/// # Ok(())
/// # }
/// ```
pub struct Manager {
    native: NativeManager,
    pairs: u32,
    cancel: Option<CancelHook>,
    work: Option<Work>,
    nodes: usize,
}

impl fmt::Debug for Manager {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Manager")
            .field("pairs", &self.pairs)
            .field("stats", &self.native.stats())
            .finish_non_exhaustive()
    }
}

impl Manager {
    /// A manager with every bit pair of the session declared: `b0`,
    /// `b0_next`, `b1`, `b1_next` and so on up to [`PAIRS`] pairs, in that
    /// order. A new manager is how a session resets between revisions that
    /// may not share nodes.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] if the underlying manager rejects the order.
    pub fn new(limits: &Limits) -> Result<Self, Error> {
        Self::with_bits((0..PAIRS).map(|bit| format!("b{bit}")), limits)
    }

    /// A manager whose bit `i` is called `names[i]`, its twin
    /// `names[i]_next`, declared in that order. The engine's own models use
    /// [`new`](Self::new); a hand-written relation or the whole-value model
    /// names its bits itself, and the names enter the content identities.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] if a name repeats or there are too many.
    ///
    /// ```
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::Limits;
    ///
    /// let m = Manager::with_bits(["v0b0", "v0b1"], &Limits::default()).unwrap();
    /// assert_eq!(m.pairs(), 2);
    /// assert_eq!(m.name(Bit(1).current()), Some("v0b1"));
    /// ```
    pub fn with_bits<I, S>(names: I, limits: &Limits) -> Result<Self, Error>
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let mut order = Vec::new();
        for name in names {
            let name = name.into();
            let twin = format!("{name}_next");
            order.push(name);
            order.push(twin);
        }
        let pairs = u32::try_from(order.len() / 2)
            .ok()
            .filter(|pairs| pairs.checked_mul(2).is_some())
            .ok_or_else(|| Error::Bug("too many state bits for one manager".to_owned()))?;
        Ok(Self {
            native: NativeManager::from_order(order, limits.config())?,
            pairs,
            cancel: limits.cancel.clone(),
            work: limits.work.clone(),
            nodes: 0,
        })
    }

    /// The number of bit pairs declared.
    #[must_use]
    pub fn pairs(&self) -> u32 {
        self.pairs
    }

    /// The underlying manager.
    #[must_use]
    pub fn native(&self) -> &NativeManager {
        &self.native
    }

    /// The underlying manager, for operations.
    pub fn native_mut(&mut self) -> &mut NativeManager {
        &mut self.native
    }

    /// Stops the run if the session's cancel hook has fired. Diagram
    /// operations poll the hook themselves; loops around many small
    /// operations call this.
    ///
    /// # Errors
    ///
    /// [`Error::Stopped`] with [`StopReason::Canceled`].
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_symbolic::bdd::Manager;
    /// use dive_symbolic::{Error, Limits, StopReason};
    ///
    /// let m = Manager::new(&Limits::default().with_cancel(Arc::new(|| true))).unwrap();
    /// assert_eq!(m.check(), Err(Error::Stopped(StopReason::Canceled)));
    /// ```
    pub fn check(&self) -> Result<(), Error> {
        if self.cancel.as_ref().is_some_and(|hook| hook()) {
            Err(Error::Stopped(StopReason::Canceled))
        } else {
            Ok(())
        }
    }

    /// Counts one operation and the nodes the one before it added.
    fn charge(&mut self) -> Result<(), Error> {
        let Some(work) = &self.work else {
            return Ok(());
        };
        let nodes = self.native.stats().nodes;
        let added = nodes.saturating_sub(std::mem::replace(&mut self.nodes, nodes));
        work.charge(u64::try_from(added).unwrap_or(u64::MAX).saturating_add(1))
    }

    /// The name of `var`: `b<i>` or `b<i>_next` in a session's manager.
    #[must_use]
    pub fn name(&self, var: Var) -> Option<&str> {
        self.native.var_name(var)
    }

    /// The constant function `value`.
    #[must_use]
    pub fn constant(&self, value: bool) -> Bdd {
        self.native.constant(value)
    }

    /// Whether `f` is the constant true.
    #[must_use]
    pub fn is_true(&self, f: &Bdd) -> bool {
        self.native.is_true(f)
    }

    /// Whether `f` is the constant false.
    #[must_use]
    pub fn is_false(&self, f: &Bdd) -> bool {
        self.native.is_false(f)
    }

    /// The function that is `bit`'s value in the current state: the Python
    /// engine's `self.b.var(name)`.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a bit that is not declared.
    pub fn current(&mut self, bit: Bit) -> Result<Bdd, Error> {
        Ok(self.native.var(bit.current())?)
    }

    /// The function that is `bit`'s value in the next state:
    /// `self.b.var(name + "_next")`.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a bit that is not declared.
    pub fn next(&mut self, bit: Bit) -> Result<Bdd, Error> {
        Ok(self.native.var(bit.next())?)
    }

    /// `~f`.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn not(&mut self, f: &Bdd) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.not(f)?)
    }

    /// `f & g`.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn and(&mut self, f: &Bdd, g: &Bdd) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.and(f, g)?)
    }

    /// `f | g`.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn or(&mut self, f: &Bdd, g: &Bdd) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.or(f, g)?)
    }

    /// `f ^ g`.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn xor(&mut self, f: &Bdd, g: &Bdd) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.xor(f, g)?)
    }

    /// `f.equiv(g)`: true where both agree.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn equiv(&mut self, f: &Bdd, g: &Bdd) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.equiv(f, g)?)
    }

    /// `self.b.ite(condition, then, otherwise)`.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn ite(&mut self, condition: &Bdd, then: &Bdd, otherwise: &Bdd) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.ite(condition, then, otherwise)?)
    }

    /// The conjunction of `terms`, true when there are none.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn conjunction<'a>(
        &mut self,
        terms: impl IntoIterator<Item = &'a Bdd>,
    ) -> Result<Bdd, Error> {
        let mut value = self.constant(true);
        for term in terms {
            self.charge()?;
            value = self.native.and(&value, term)?;
        }
        Ok(value)
    }

    /// The disjunction of `terms`, false when there are none.
    ///
    /// # Errors
    ///
    /// A stop.
    pub fn any<'a>(&mut self, terms: impl IntoIterator<Item = &'a Bdd>) -> Result<Bdd, Error> {
        let mut value = self.constant(false);
        for term in terms {
            self.charge()?;
            value = self.native.or(&value, term)?;
        }
        Ok(value)
    }

    /// The states in which the number read from `bits`, least significant
    /// first, is `value`.
    ///
    /// # Errors
    ///
    /// A stop.
    ///
    /// ```
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::{Error, Limits};
    ///
    /// # fn main() -> Result<(), Error> {
    /// let mut m = Manager::new(&Limits::default())?;
    /// let bits = [m.current(Bit(0))?, m.current(Bit(1))?];
    /// let two = m.encoding(&bits, 2)?;
    /// assert_eq!(m.pick(&two, &[Bit(0), Bit(1)])?, Some(vec![false, true]));
    /// # Ok(())
    /// # }
    /// ```
    pub fn encoding(&mut self, bits: &[Bdd], value: u64) -> Result<Bdd, Error> {
        let mut result = self.constant(true);
        for (position, bit) in bits.iter().enumerate() {
            let set = u32::try_from(position)
                .ok()
                .and_then(|shift| value.checked_shr(shift))
                .is_some_and(|rest| rest & 1 == 1);
            let literal = if set {
                bit.clone()
            } else {
                self.native.not(bit)?
            };
            result = self.native.and(&result, &literal)?;
        }
        Ok(result)
    }

    /// The states in which the number read from `bits` is at most `maximum`.
    ///
    /// # Errors
    ///
    /// A stop.
    ///
    /// ```
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::{Error, Limits};
    ///
    /// # fn main() -> Result<(), Error> {
    /// let mut m = Manager::new(&Limits::default())?;
    /// let bits = [m.current(Bit(0))?, m.current(Bit(1))?];
    /// let allowed = m.domain(&bits, 2)?;
    /// assert_eq!(m.sat_count(&allowed, &[Bit(0), Bit(1)])?, 3u8.into());
    /// # Ok(())
    /// # }
    /// ```
    pub fn domain(&mut self, bits: &[Bdd], maximum: u64) -> Result<Bdd, Error> {
        let mut allowed = self.constant(false);
        for value in 0..=maximum {
            self.check()?;
            let one = self.encoding(bits, value)?;
            allowed = self.native.or(&allowed, &one)?;
        }
        Ok(allowed)
    }

    /// The relation part of a simultaneous assignment: each bit's next value
    /// equals its expression. The part quantifies the assigned bits and
    /// renames their twins back, in the order of `updates`.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a bit that is not declared.
    ///
    /// ```
    /// use dive_bdd::ImageAction;
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::{Error, Limits};
    ///
    /// # fn main() -> Result<(), Error> {
    /// let mut m = Manager::new(&Limits::default())?;
    /// let x = m.current(Bit(0))?;
    /// let flipped = m.not(&x)?;
    /// let flip = m.assignment(&[(Bit(0), flipped.clone())])?;
    /// let action = ImageAction { guard: m.constant(true), parts: vec![flip] };
    /// assert_eq!(m.image(&x, &[action], 1)?, flipped);
    /// # Ok(())
    /// # }
    /// ```
    pub fn assignment(&mut self, updates: &[(Bit, Bdd)]) -> Result<ImagePart<Bdd>, Error> {
        let mut relation = self.constant(true);
        for (bit, value) in updates {
            let twin = self.native.var(bit.next())?;
            let equal = self.native.equiv(&twin, value)?;
            relation = self.native.and(&relation, &equal)?;
        }
        Ok(ImagePart {
            relation,
            quantify: updates.iter().map(|(bit, _)| bit.current()).collect(),
            rename: updates
                .iter()
                .map(|(bit, _)| (bit.next(), bit.current()))
                .collect(),
        })
    }

    /// `self.b.exist(vars, f)`.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a variable that is not declared.
    pub fn exist(&mut self, f: &Bdd, vars: &[Var]) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.exist(f, vars)?)
    }

    /// `cudd.and_exists(f, g, vars)`: `exists vars. f & g` in one pass.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a variable that is not declared.
    pub fn and_exists(&mut self, f: &Bdd, g: &Bdd, vars: &[Var]) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.and_exists(f, g, vars)?)
    }

    /// `self.b.let(pairs, f)` for a map from variables to variables: each
    /// `from` is replaced by its `to`, simultaneously.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a repeated or undeclared variable.
    pub fn rename(&mut self, f: &Bdd, pairs: &[(Var, Var)]) -> Result<Bdd, Error> {
        Ok(self.native.rename(f, pairs)?)
    }

    /// `f` over the next state: each of `bits` replaced by its twin.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a repeated or undeclared bit.
    pub fn prime(&mut self, f: &Bdd, bits: &[Bit]) -> Result<Bdd, Error> {
        let pairs: Vec<_> = bits.iter().map(|bit| (bit.current(), bit.next())).collect();
        self.rename(f, &pairs)
    }

    /// `f` over the current state: the twin of each of `bits` replaced by
    /// the bit.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a repeated or undeclared bit.
    ///
    /// ```
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::{Error, Limits};
    ///
    /// # fn main() -> Result<(), Error> {
    /// let mut m = Manager::new(&Limits::default())?;
    /// let x = m.current(Bit(0))?;
    /// let primed = m.prime(&x, &[Bit(0)])?;
    /// assert_eq!(primed, m.next(Bit(0))?);
    /// assert_eq!(m.unprime(&primed, &[Bit(0)])?, x);
    /// # Ok(())
    /// # }
    /// ```
    pub fn unprime(&mut self, f: &Bdd, bits: &[Bit]) -> Result<Bdd, Error> {
        let pairs: Vec<_> = bits.iter().map(|bit| (bit.next(), bit.current())).collect();
        self.rename(f, &pairs)
    }

    /// `self.b.let(dict(update), f)`: each current-state bit of `update`
    /// replaced by its function, simultaneously. This is the weakest
    /// precondition of an effect.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a repeated or undeclared bit.
    ///
    /// ```
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::{Error, Limits};
    ///
    /// # fn main() -> Result<(), Error> {
    /// let mut m = Manager::new(&Limits::default())?;
    /// let (x, y) = (m.current(Bit(0))?, m.current(Bit(1))?);
    /// let swapped = m.compose(&x, &[(Bit(0), y.clone()), (Bit(1), x.clone())])?;
    /// assert_eq!(swapped, y);
    /// # Ok(())
    /// # }
    /// ```
    pub fn compose(&mut self, f: &Bdd, update: &[(Bit, Bdd)]) -> Result<Bdd, Error> {
        let substitution: Vec<_> = update
            .iter()
            .map(|(bit, value)| (bit.current(), value.clone()))
            .collect();
        self.charge()?;
        Ok(self.native.compose(f, &substitution)?)
    }

    /// `self.b.let(point, f)` for a map from bits to truth values: `f` with
    /// those current-state bits fixed.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a repeated or undeclared bit.
    pub fn restrict(&mut self, f: &Bdd, point: &[(Bit, bool)]) -> Result<Bdd, Error> {
        let substitution: Vec<_> = point
            .iter()
            .map(|&(bit, value)| (bit.current(), self.constant(value)))
            .collect();
        self.charge()?;
        Ok(self.native.compose(f, &substitution)?)
    }

    /// `self.b.cube(point)`: the states with these current-state bit values.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a bit that is not declared.
    pub fn cube(&mut self, point: &[(Bit, bool)]) -> Result<Bdd, Error> {
        let literals: Vec<_> = point
            .iter()
            .map(|&(bit, value)| (bit.current(), value))
            .collect();
        Ok(self.native.cube(&literals)?)
    }

    /// `self.b.pick(f, care_vars=bits)`: one state of `f`, as the value of
    /// each of `bits` in the order given, or `None` when `f` is false. It is
    /// the first state in the order that reads the bits by level with false
    /// before true, which is the state CUDD picks.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] if `f` depends on a variable outside the current-state
    /// `bits`, or for a bit that is not declared.
    ///
    /// ```
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::{Error, Limits};
    ///
    /// # fn main() -> Result<(), Error> {
    /// let mut m = Manager::new(&Limits::default())?;
    /// let y = m.current(Bit(1))?;
    /// assert_eq!(m.pick(&y, &[Bit(1), Bit(0)])?, Some(vec![true, false]));
    /// assert!(matches!(m.pick(&y, &[Bit(1), Bit(5000)]), Err(Error::Bug(_))));
    /// let nowhere = m.constant(false);
    /// assert_eq!(m.pick(&nowhere, &[Bit(0)])?, None);
    /// # Ok(())
    /// # }
    /// ```
    pub fn pick(&self, f: &Bdd, bits: &[Bit]) -> Result<Option<Vec<bool>>, Error> {
        let care = self.care(bits)?;
        match self.native.pick(f, &care)? {
            Some(assignment) => point(&care, &assignment).map(Some),
            None => Ok(None),
        }
    }

    /// `self.b.pick_iter(f, bits)`: every state of `f`, each as the value of
    /// each of `bits` in the order given. The states come in the order that
    /// reads the bits by level with false before true; CUDD lists the same
    /// states in another order.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] if `f` depends on a variable outside the current-state
    /// `bits`, or for a bit that is not declared.
    ///
    /// ```
    /// use dive_symbolic::bdd::{Bit, Manager};
    /// use dive_symbolic::{Error, Limits};
    ///
    /// # fn main() -> Result<(), Error> {
    /// let mut m = Manager::new(&Limits::default())?;
    /// let y = m.current(Bit(1))?;
    /// let states: Vec<Vec<bool>> = m.pick_iter(&y, &[Bit(1), Bit(0)])?.collect::<Result<_, _>>()?;
    /// assert_eq!(states, [[true, false], [true, true]]);
    /// # Ok(())
    /// # }
    /// ```
    pub fn pick_iter(
        &self,
        f: &Bdd,
        bits: &[Bit],
    ) -> Result<impl Iterator<Item = Result<Vec<bool>, Error>> + '_, Error> {
        let care = self.care(bits)?;
        let states = self.native.pick_iter(f, &care)?;
        Ok(states.map(move |assignment| point(&care, &assignment)))
    }

    /// The current-state variables of `bits`, each of them declared. The
    /// underlying picks would give an undeclared care variable a value.
    fn care(&self, bits: &[Bit]) -> Result<Vec<Var>, Error> {
        bits.iter()
            .map(|bit| {
                if bit.0 < self.pairs {
                    Ok(bit.current())
                } else {
                    Err(BddError::UnknownVariable(bit.current()).into())
                }
            })
            .collect()
    }

    /// The exact number of assignments to the current-state `bits` that
    /// satisfy `f`, at any width. Bits `f` does not read are free.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] if `f` depends on a variable outside the current-state
    /// `bits`.
    pub fn sat_count(&self, f: &Bdd, bits: &[Bit]) -> Result<BigUint, Error> {
        let vars: Vec<_> = bits.iter().map(|bit| bit.current()).collect();
        Ok(self.native.sat_count(f, &vars)?)
    }

    /// `f.support`: the variables `f` depends on, by level.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a handle of another manager.
    pub fn support(&self, f: &Bdd) -> Result<Vec<Var>, Error> {
        Ok(self.native.support(f)?)
    }

    /// `f.dag_size`: the nodes of `f`, counting the terminal.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a handle of another manager.
    pub fn dag_size(&self, f: &Bdd) -> Result<usize, Error> {
        Ok(self.native.dag_size(f)?)
    }

    /// [`Manager::dag_size`] when it is at most `limit`, else `None`, which
    /// takes no longer for a larger diagram.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a handle of another manager.
    pub(crate) fn dag_size_within(&self, f: &Bdd, limit: usize) -> Result<Option<usize>, Error> {
        Ok(self.native.dag_size_within(f, limit)?)
    }

    /// The top decision of `f`: `f.var`, `f.low` and `f.high`, with the
    /// complement of the edge to `f` already applied to both children.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a handle of another manager.
    pub fn node(&self, f: &Bdd) -> Result<BddNode<Bdd>, Error> {
        Ok(self.native.node(f)?)
    }

    /// `f.negated`: whether the edge to `f` is complemented, that is, whether
    /// `f` is false where every variable is true.
    ///
    /// # Errors
    ///
    /// [`Error::Bug`] for a handle of another manager.
    pub fn is_complemented(&self, f: &Bdd) -> Result<bool, Error> {
        Ok(self.native.is_complemented(f)?)
    }

    /// The union over `actions` of the successors of `states`: for each
    /// action, the guard, then each part's `and_exists` and rename in order.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for an undeclared variable.
    pub fn image(
        &mut self,
        states: &Bdd,
        actions: &[ImageAction<Bdd>],
        threads: usize,
    ) -> Result<Bdd, Error> {
        self.charge()?;
        Ok(self.native.image(states, actions, threads)?)
    }

    /// Decision nodes held, the peak, and the collection count.
    #[must_use]
    pub fn stats(&self) -> Stats {
        self.native.stats()
    }

    /// Reclaims the nodes of functions without handles now.
    pub fn collect_garbage(&mut self) {
        self.native.collect_garbage();
    }
}
