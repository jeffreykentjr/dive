//! Whether TLC can compare all of some values without an error.
//!
//! The proof joins a description of each value, its [`Shape`]. A value and its
//! shape share their parts alike, and each shared part is read once: a tuple
//! `<<v, v>>` of such a tuple, and so on, has 2^n paths to its leaves.

use std::collections::HashMap;
use std::sync::Arc;

use crate::construction::ConstructionError;
use crate::value::{FcnRepr, SetRepr};
use crate::walk::owned;
use crate::{Atom, Value};

/// A conservative description of which TLC comparisons can fail. If the join of two
/// values' shapes is not `Conflict`, TLC compares them without error.
#[derive(Clone, Debug)]
pub(crate) enum Shape {
    Bottom,
    AnyMv,
    TypedMv(u16),
    Bool,
    Int,
    Str,
    Set(Arc<Shape>),
    Fcn(Arc<Shape>, Arc<Shape>),
    /// Functions with string domains (records, literal or not), by field-name
    /// list: two of them with different names are told apart by their names
    /// alone, and two with the same names compare field by field. The names
    /// are in stored order (see [`Shapes::join_fields`]).
    Rcd(Arc<Vec<Row>>),
    Conflict,
}

/// A list of field names and the shape of each field.
type Row = (Vec<Atom>, Vec<Shape>);

impl Shape {
    pub(crate) fn is_conflict(&self) -> bool {
        matches!(self, Self::Conflict)
    }

    /// Whether another shape, or the proof, has this one too.
    fn shared(&self) -> bool {
        match self {
            Self::Set(part) | Self::Fcn(_, part) => Arc::strong_count(part) > 1,
            Self::Rcd(rows) => Arc::strong_count(rows) > 1,
            _ => false,
        }
    }

    fn address(&self) -> Option<(usize, usize)> {
        match self {
            Self::Set(part) => Some((Arc::as_ptr(part) as usize, 0)),
            Self::Fcn(keys, values) => {
                Some((Arc::as_ptr(keys) as usize, Arc::as_ptr(values) as usize))
            }
            Self::Rcd(rows) => Some((Arc::as_ptr(rows) as usize, 1)),
            _ => None,
        }
    }
}

/// What the proof does at each step: nothing, or ask whether to go on.
pub(crate) trait Step {
    /// The stop, or a failed allocation.
    type Stop: From<ConstructionError>;
    fn step(&mut self) -> Result<(), Self::Stop>;
}

/// A step of a walk that cannot return a stop ([`crate::stop`]).
pub(crate) struct Ticks;

/// No stop: [`Ticks`] unwinds instead. A failed allocation ends as in `Vec`.
pub(crate) enum Never {}

impl From<ConstructionError> for Never {
    fn from(_: ConstructionError) -> Self {
        std::alloc::handle_alloc_error(std::alloc::Layout::new::<Shape>())
    }
}

impl Step for Ticks {
    type Stop = Never;
    #[inline]
    fn step(&mut self) -> Result<(), Never> {
        crate::stop::tick();
        Ok(())
    }
}

impl Step for &mut (dyn FnMut() -> bool + '_) {
    type Stop = ConstructionError;
    #[inline]
    fn step(&mut self) -> Result<(), ConstructionError> {
        crate::construction::checkpoint(&mut **self)
    }
}

/// One proof. The values read must outlive it.
pub(crate) struct Shapes<S> {
    step: S,
    /// The shape of a set or function, by its address.
    known: HashMap<usize, Shape>,
    /// What two shapes join to, by their addresses. It holds all three, so that
    /// no address is used again.
    joined: HashMap<[(usize, usize); 2], [Shape; 3]>,
}

impl<S: Step> Shapes<S> {
    pub(crate) fn new(step: S) -> Self {
        Self {
            step,
            known: HashMap::new(),
            joined: HashMap::new(),
        }
    }

    /// The join of the shapes of `values`.
    pub(crate) fn join_all<'a>(
        &mut self,
        values: impl Iterator<Item = &'a Value>,
    ) -> Result<Shape, S::Stop> {
        let mut all = Shape::Bottom;
        for value in values {
            // Records join into the accumulated record shape in place, without
            // building a shape of their own.
            if let (Shape::Rcd(rows), Value::Fcn(f)) = (&mut all, value)
                && let FcnRepr::Record(fields) = &f.0.repr
            {
                let rows = Arc::make_mut(rows);
                let Ok(_guard) = crate::depth::Guard::enter() else {
                    return Ok(Shape::Conflict);
                };
                self.step.step()?;
                let shape = |shapes: &mut Self, at: usize| shapes.shape(&fields[at].1);
                if !self.join_fields(rows, fields, |(name, _)| name, shape)? {
                    return Ok(Shape::Conflict);
                }
                continue;
            }
            let shape = self.shape(value)?;
            all = self.join(all, shape)?;
            if all.is_conflict() {
                break;
            }
        }
        Ok(all)
    }

    fn shape(&mut self, value: &Value) -> Result<Shape, S::Stop> {
        self.step.step()?;
        let address = match value {
            Value::Bool(_) => return Ok(Shape::Bool),
            Value::Int(_) | Value::BigInt(_) => return Ok(Shape::Int),
            Value::Str(_) => return Ok(Shape::Str),
            Value::Model(a) => return Ok(a.mv_type().map_or(Shape::AnyMv, Shape::TypedMv)),
            Value::Set(set) => owned(&set.0),
            Value::Fcn(f) => owned(&f.0),
        };
        if let Some(address) = address
            && let Some(known) = self.known.get(&address)
        {
            return Ok(known.clone());
        }
        // Very deep values simply take the exact (slow) path.
        let Ok(_guard) = crate::depth::Guard::enter() else {
            return Ok(Shape::Conflict);
        };
        let shape = self.compound(value)?;
        if let Some(address) = address {
            self.known.insert(address, shape.clone());
        }
        Ok(shape)
    }

    fn compound(&mut self, value: &Value) -> Result<Shape, S::Stop> {
        let set = |elements: Shape| match elements {
            Shape::Conflict => Shape::Conflict,
            elements => Shape::Set(Arc::new(elements)),
        };
        let function = |keys: Shape, values: Shape| match (keys, values) {
            (Shape::Conflict, _) | (_, Shape::Conflict) => Shape::Conflict,
            (keys, values) => Shape::Fcn(Arc::new(keys), Arc::new(values)),
        };
        Ok(match value {
            Value::Set(s) => match s.repr() {
                SetRepr::Enum => match s.0.elems.get() {
                    Some(elements) => set(self.join_all(elements.iter())?),
                    None => Shape::Conflict,
                },
                SetRepr::Interval(..) => set(Shape::Int),
                _ => Shape::Conflict,
            },
            Value::Fcn(f) => match &f.0.repr {
                FcnRepr::Tuple(elements) => {
                    let domain = if elements.is_empty() {
                        Shape::Bottom
                    } else {
                        Shape::Int
                    };
                    function(domain, self.join_all(elements.iter())?)
                }
                FcnRepr::Record(fields) => {
                    let mut rows = Vec::new();
                    let shape = |shapes: &mut Self, at: usize| shapes.shape(&fields[at].1);
                    if self.join_fields(&mut rows, fields, |(name, _)| name, shape)? {
                        Shape::Rcd(Arc::new(rows))
                    } else {
                        Shape::Conflict
                    }
                }
                // An empty explicit domain would pass for the empty tuple.
                FcnRepr::General(pairs) if pairs.is_empty() => Shape::Conflict,
                FcnRepr::General(pairs) => {
                    let keys = self.join_all(pairs.iter().map(|(key, _)| key))?;
                    function(keys, self.join_all(pairs.iter().map(|(_, value)| value))?)
                }
            },
            _ => Shape::Conflict,
        })
    }

    /// Joins one record's field shapes into `rows`, keyed by its field names in
    /// stored order; `false` on a conflict. The same names stored in another
    /// order (records built under different name orders) are a conflict, so the
    /// key never pairs fields by position wrongly.
    fn join_fields<'a, N>(
        &mut self,
        rows: &mut Vec<Row>,
        names: &'a [N],
        name: impl Fn(&'a N) -> &'a Atom,
        mut field: impl FnMut(&mut Self, usize) -> Result<Shape, S::Stop>,
    ) -> Result<bool, S::Stop> {
        for (known, mine) in rows.iter_mut() {
            self.step.step()?;
            if known.len() != names.len() || known.iter().zip(names).any(|(a, b)| a != name(b)) {
                continue;
            }
            for (at, mine) in mine.iter_mut().enumerate() {
                let theirs = field(self, at)?;
                *mine = self.join(std::mem::replace(mine, Shape::Bottom), theirs)?;
                if mine.is_conflict() {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        for (known, _) in rows.iter() {
            if known.len() != names.len() {
                continue;
            }
            let mut same = true;
            for other in names {
                self.step.step()?;
                same &= known.contains(name(other));
            }
            if same {
                return Ok(false);
            }
        }
        let allocation = |_| S::Stop::from(ConstructionError::Allocation);
        let (mut keys, mut shapes) = (Vec::new(), Vec::new());
        keys.try_reserve_exact(names.len()).map_err(allocation)?;
        shapes.try_reserve_exact(names.len()).map_err(allocation)?;
        for (at, key) in names.iter().enumerate() {
            let shape = field(self, at)?;
            if shape.is_conflict() {
                return Ok(false);
            }
            keys.push(name(key).clone());
            shapes.push(shape);
        }
        rows.try_reserve(1).map_err(allocation)?;
        rows.push((keys, shapes));
        Ok(true)
    }

    pub(crate) fn join(&mut self, a: Shape, b: Shape) -> Result<Shape, S::Stop> {
        use Shape::{AnyMv, Bool, Bottom, Conflict, Fcn, Int, Rcd, Set, Str, TypedMv};
        self.step.step()?;
        let (Some(first), Some(second)) = (a.address(), b.address()) else {
            return Ok(match (a, b) {
                (Conflict, _) | (_, Conflict) => Conflict,
                (Bottom | AnyMv, x) | (x, Bottom | AnyMv) => x,
                (TypedMv(s), TypedMv(t)) if s == t => TypedMv(s),
                (Bool, Bool) => Bool,
                (Int, Int) => Int,
                (Str, Str) => Str,
                _ => Conflict,
            });
        };
        if first == second {
            return Ok(a);
        }
        let keep = a.shared() && b.shared();
        if keep && let Some([_, _, joined]) = self.joined.get(&[first, second]) {
            return Ok(joined.clone());
        }
        let operands = keep.then(|| (a.clone(), b.clone()));
        let part = Arc::<Shape>::unwrap_or_clone;
        let joined = match (a, b) {
            (Set(x), Set(y)) => match self.join(part(x), part(y))? {
                Conflict => Conflict,
                joined => Set(Arc::new(joined)),
            },
            (Fcn(k1, v1), Fcn(k2, v2)) => {
                let keys = self.join(part(k1), part(k2))?;
                match (keys, self.join(part(v1), part(v2))?) {
                    (Conflict, _) | (_, Conflict) => Conflict,
                    (keys, values) => Fcn(Arc::new(keys), Arc::new(values)),
                }
            }
            (Rcd(mut rows), Rcd(others)) => self
                .join_rows(&mut rows, &others)?
                .then_some(rows)
                .map_or(Conflict, Rcd),
            // Only the empty tuple compares with a record without error (TLC's
            // `toRcd` of `<<>>`, and `FcnRcdValue.compareTo` by size); any other
            // tuple or function fails in one of the two directions.
            (Rcd(rows), Fcn(keys, values)) | (Fcn(keys, values), Rcd(rows))
                if matches!((&*keys, &*values), (Bottom, Bottom)) =>
            {
                Rcd(rows)
            }
            _ => Conflict,
        };
        if let Some((a, b)) = operands {
            self.joined.insert([first, second], [a, b, joined.clone()]);
        }
        Ok(joined)
    }

    /// Joins the rows of a record shape into another, name list by name list.
    fn join_rows(&mut self, rows: &mut Arc<Vec<Row>>, others: &[Row]) -> Result<bool, S::Stop> {
        let rows = Arc::make_mut(rows);
        for (names, fields) in others {
            let shape = |_: &mut Self, at: usize| Ok(fields[at].clone());
            if !self.join_fields(rows, names, |name| name, shape)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The join of the shapes of `values`, for an operation that returns no stop.
pub(crate) fn join_all<'a>(values: impl Iterator<Item = &'a Value>) -> Shape {
    match Shapes::new(Ticks).join_all(values) {
        Ok(shape) => shape,
        Err(never) => match never {},
    }
}
