//! What a walk over sets already found.
//!
//! A set built from shared parts, as `v \X v` is, has far more paths than
//! parts, and a walk that reads each path to a part takes 2^n steps. So a walk
//! past its first `PLAIN` sets keeps what it finds and reads each set once.
//! The answers, and the sets they are about, live as long as the outermost walk
//! of the thread.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::value::{FcnRepr, Set, SetRepr};
use crate::{Ctx, Value};

/// What a walk asks about a set. TLC's 32-bit sizes are another question than
/// mathematical ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Question {
    /// Whether it is infinite.
    Infinite,
    /// Its size, `None` when it is not known.
    QuietSize,
    /// Its size, as `size()` in TLC (`true`) or exactly.
    Size(bool),
    /// Whether it is empty, in TLC (`true`) or exactly.
    Empty(bool),
    /// Whether its written storage is empty (`print::concrete_empty`).
    Explicit,
    /// A question of the crate that evaluates.
    Asked(u8),
}

/// A number, a yes or no as one, or `None` for a set that has no answer.
pub type Answer = Option<u128>;

/// What a walk asks about two values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Both {
    /// Whether `tlc::equals` finds them equal.
    Equals,
    /// Whether `tlc::compare` does.
    Compare,
    /// Whether the comparison of a controlled construction does.
    Checked,
    /// Whether the first is a member of the second.
    Member,
    /// [`member_once`].
    Asked,
}

/// Two values, what is asked about them, in which semantics, and whether the
/// walk leaves no marks ([`crate::value::quiet`]).
type Pair = (Both, Ctx, bool, usize, usize);

/// The sets a walk reads before it keeps anything.
pub(crate) const PLAIN: usize = 64;

/// The values it reads before it keeps a pair. A comparison of two plain
/// values is then as it was.
const PLAIN_PAIRS: usize = 1 << 12;

#[derive(Default)]
struct Walk {
    open: usize,
    entered: usize,
    found: HashMap<(usize, Question), (Value, Answer)>,
    pairs: HashMap<Pair, (Value, Value)>,
}

thread_local! {
    static WALK: RefCell<Walk> = RefCell::default();
}

/// The set's identity while it is alive.
pub(crate) fn identity(set: &Set) -> usize {
    std::sync::Arc::as_ptr(&set.0) as usize
}

/// A question being answered.
struct Open;

impl Drop for Open {
    fn drop(&mut self) {
        let done = WALK.with(|walk| {
            let mut walk = walk.borrow_mut();
            walk.open -= 1;
            (walk.open == 0).then(|| std::mem::take(&mut *walk))
        });
        // Dropping a set may run code of its own.
        drop(done);
    }
}

/// The answer to `question` about `set`: what the walk found, or `run`'s.
/// An error is an answer to this question alone.
pub(crate) fn once<E>(
    question: Question,
    set: &Set,
    run: impl FnOnce() -> Result<Answer, E>,
) -> Result<Answer, E> {
    at(question, identity(set), || Value::Set(set.clone()), run)
}

/// `once` for any value. `question` must be answered from the value alone.
///
/// # Errors
/// `run`'s.
pub fn ask<E>(
    question: Question,
    value: &Value,
    run: impl FnOnce() -> Result<Answer, E>,
) -> Result<Answer, E> {
    match address(value) {
        Some(address) => at(question, address, || value.clone(), run),
        None => run(),
    }
}

/// The identity of a set or function while it is alive.
fn address(value: &Value) -> Option<usize> {
    match value {
        Value::Set(set) => Some(identity(set)),
        Value::Fcn(f) => Some(std::sync::Arc::as_ptr(&f.0) as usize),
        _ => None,
    }
}

/// The address of a part that has another owner. A part with one owner is met
/// once for each time its owner is, so a walk that keeps what it found by these
/// addresses reads each part once.
pub(crate) fn owned<T>(part: &std::sync::Arc<T>) -> Option<usize> {
    (std::sync::Arc::strong_count(part) > 1).then_some(std::sync::Arc::as_ptr(part) as usize)
}

/// The address of a set or function that has another owner, while it is alive.
#[must_use]
pub fn shared(value: &Value) -> Option<usize> {
    match value {
        Value::Set(set) => owned(&set.0),
        Value::Fcn(f) => owned(&f.0),
        _ => None,
    }
}

/// Whether `a` and `b` are one set or function, in one place.
pub(crate) fn one(a: &Value, b: &Value) -> bool {
    address(a).is_some_and(|a| address(b) == Some(a))
}

fn at<E>(
    question: Question,
    address: usize,
    value: impl FnOnce() -> Value,
    run: impl FnOnce() -> Result<Answer, E>,
) -> Result<Answer, E> {
    let key = (address, question);
    let found = WALK.with(|walk| {
        let mut walk = walk.borrow_mut();
        if let Some((_, answer)) = walk.found.get(&key) {
            return Some(*answer);
        }
        walk.open += 1;
        walk.entered += 1;
        None
    });
    if let Some(answer) = found {
        return Ok(answer);
    }
    let _open = Open;
    let answer = run()?;
    WALK.with(|walk| {
        let mut walk = walk.borrow_mut();
        if walk.entered > PLAIN {
            walk.found.insert(key, (value(), answer));
        }
    });
    Ok(answer)
}

/// Whether `value` has a part that is a set or a function.
fn nested(value: &Value) -> bool {
    match value {
        Value::Set(set) => match set.repr() {
            SetRepr::Raw(elements) => elements.iter().any(|x| address(x).is_some()),
            SetRepr::Enum => set
                .stored_elements()
                .is_none_or(|elements| elements.iter().any(|x| address(x).is_some())),
            SetRepr::Interval(..) => false,
            _ => true,
        },
        Value::Fcn(f) => match &f.0.repr {
            FcnRepr::Tuple(parts) => parts.iter().any(|x| address(x).is_some()),
            _ => true,
        },
        _ => false,
    }
}

/// What `run` finds about `a` and `b`, or `same` when the walk found that
/// before. Two values that are alike and built from shared parts, but not from
/// the same ones, have 2^n paths to a pair of parts.
pub(crate) fn pair<T: PartialEq, E>(
    both: Both,
    ctx: Ctx,
    (a, b): (&Value, &Value),
    same: T,
    run: impl FnOnce() -> Result<T, E>,
) -> Result<T, E> {
    let (Some(first), Some(second)) = (address(a), address(b)) else {
        return run();
    };
    let key = || (both, ctx, crate::value::quiet::active(), first, second);
    let known = WALK.with(|walk| {
        let mut walk = walk.borrow_mut();
        if walk.entered > PLAIN_PAIRS && walk.pairs.contains_key(&key()) {
            return true;
        }
        walk.open += 1;
        walk.entered += 1;
        false
    });
    if known {
        return Ok(same);
    }
    let _open = Open;
    let answer = run()?;
    if answer == same {
        WALK.with(|walk| {
            let mut walk = walk.borrow_mut();
            if walk.entered > PLAIN_PAIRS && nested(a) {
                walk.pairs.insert(key(), (a.clone(), b.clone()));
            }
        });
    }
    Ok(answer)
}

/// Whether `run` finds `x` to be a member of `set`, asked once in a walk for
/// each pair that is one. The answer must depend on the two values alone.
///
/// # Errors
/// `run`'s.
pub fn member_once<E>(
    ctx: Ctx,
    x: &Value,
    set: &Value,
    run: impl FnOnce() -> Result<bool, E>,
) -> Result<bool, E> {
    pair(Both::Asked, ctx, (x, set), true, run)
}

/// Runs `run`, which evaluates an expression, outside the walk around it.
pub(crate) fn apart<T>(run: impl FnOnce() -> T) -> T {
    struct Back(Option<Walk>);
    impl Drop for Back {
        fn drop(&mut self) {
            if let Some(walk) = self.0.take() {
                let inner = WALK.with(|slot| slot.replace(walk));
                drop(inner);
            }
        }
    }
    let _back = Back(Some(WALK.with(RefCell::take)));
    run()
}

/// What a walk with its own stack found, by set.
pub(crate) struct Seen<T> {
    entered: usize,
    found: HashMap<usize, T>,
}

impl<T: Copy> Seen<T> {
    pub(crate) fn new() -> Self {
        Self {
            entered: 0,
            found: HashMap::new(),
        }
    }

    /// What was kept for `set`. The set must outlive the walk.
    pub(crate) fn get(&mut self, set: &Set) -> Option<T> {
        self.entered += 1;
        if self.found.is_empty() {
            return None;
        }
        self.found.get(&identity(set)).copied()
    }

    pub(crate) fn keep(&mut self, set: &Set, found: T) {
        if self.entered > PLAIN {
            self.found.insert(identity(set), found);
        }
    }
}

/// The values that a walk with its own stack has met.
#[derive(Default)]
pub struct Met {
    read: usize,
    seen: HashMap<usize, Value>,
}

impl Met {
    /// Whether `value` was met before, once the walk is past its first
    /// values.
    pub fn again(&mut self, value: &Value) -> bool {
        self.read += 1;
        self.read > PLAIN
            && address(value)
                .is_some_and(|address| self.seen.insert(address, value.clone()).is_some())
    }
}

/// How many parts `value` has when it is written out, each time it holds them.
/// Only elements that are stored are counted.
///
/// # Errors
/// For a value nested too deeply.
pub(crate) fn parts(value: &Value) -> Result<u128, crate::ValueError> {
    fn count(value: &Value, counted: &mut Memo<u128>) -> Result<u128, crate::ValueError> {
        if address(value).is_none() {
            return Ok(1);
        }
        let _guard = crate::depth::Guard::enter()?;
        if let Some(n) = counted.get(value) {
            return Ok(n);
        }
        let mut n = 1_u128;
        let mut add = |part: &Value, counted: &mut Memo<u128>| {
            count(part, counted).map(|more| n = n.saturating_add(more))
        };
        match value {
            Value::Set(set) => {
                let stored = match set.repr() {
                    SetRepr::Raw(elements) => Some(&elements[..]),
                    _ => set.stored_elements(),
                };
                match stored {
                    Some(elements) => elements.iter().try_for_each(|x| add(x, counted))?,
                    None => set
                        .components()
                        .iter()
                        .try_for_each(|(_, part)| add(part, counted))?,
                }
            }
            Value::Fcn(f) => match &f.0.repr {
                FcnRepr::Tuple(parts) => parts.iter().try_for_each(|x| add(x, counted))?,
                _ => f.iter().try_for_each(|(key, x)| {
                    add(&key, counted)?;
                    add(x, counted)
                })?,
            },
            _ => {}
        }
        counted.keep(value, &n);
        Ok(n)
    }
    count(value, &mut Memo::default())
}

/// What one walk made of the values it met, each once past its first values.
pub struct Memo<T> {
    read: usize,
    made: HashMap<usize, (Value, T)>,
}

impl<T> Default for Memo<T> {
    fn default() -> Self {
        Self {
            read: 0,
            made: HashMap::new(),
        }
    }
}

impl<T: Clone> Memo<T> {
    /// What the walk made of `value`; counts a step otherwise.
    #[must_use]
    pub fn get(&mut self, value: &Value) -> Option<T> {
        crate::stop::tick();
        self.read += 1;
        if self.read <= PLAIN {
            return None;
        }
        self.made
            .get(&address(value)?)
            .map(|(_, made)| made.clone())
    }

    /// Keeps what the walk made of `value`.
    pub fn keep(&mut self, value: &Value, made: &T) {
        if self.read > PLAIN
            && let Some(address) = address(value)
        {
            self.made.insert(address, (value.clone(), made.clone()));
        }
    }
}

/// The borrowed values, or pairs of values, that a walk with its own stack has
/// passed. It keeps none of its first [`Passed::FREE`], so that only a value
/// larger than that pays for it.
#[derive(Default)]
pub(crate) struct Passed {
    read: u32,
    seen: HashSet<(usize, usize)>,
}

impl Passed {
    const FREE: u32 = 1 << 16;

    /// Whether the walk has passed `a` beside `b`. Both must outlive it.
    pub(crate) fn again(&mut self, a: &Value, b: &Value) -> bool {
        if self.read < Self::FREE {
            self.read += 1;
            return false;
        }
        match (address(a), address(b)) {
            (Some(a), Some(b)) => !self.seen.insert((a, b)),
            _ => false,
        }
    }
}

/// Whether two values are equal, for the pairs that one query has decided. It
/// keeps none of the first `PLAIN_PAIRS` it is asked for.
#[derive(Debug, Default)]
pub struct Known {
    read: usize,
    pairs: HashMap<(usize, usize), (Value, Value, bool)>,
}

impl Known {
    /// Nothing is known.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// What is known of `a` and `b`; counts them otherwise.
    pub fn get(&mut self, a: &Value, b: &Value) -> Option<bool> {
        if self.read <= PLAIN_PAIRS {
            self.read += 1;
            return None;
        }
        let pair = (address(a)?, address(b)?);
        self.pairs.get(&pair).map(|&(_, _, same)| same)
    }

    /// Keeps whether they are equal.
    pub fn keep(&mut self, a: &Value, b: &Value, same: bool) {
        if self.read > PLAIN_PAIRS
            && let (Some(first), Some(second)) = (address(a), address(b))
        {
            self.pairs
                .insert((first, second), (a.clone(), b.clone(), same));
        }
    }
}

/// The pairs of values that one comparison found equal, as [`pair`] keeps
/// them for the walks that have no state of their own.
#[derive(Default)]
pub(crate) struct Alike {
    read: usize,
    pairs: HashMap<(usize, usize), (Value, Value)>,
}

impl Alike {
    /// Whether the two are known to be equal; counts them otherwise.
    pub(crate) fn known(&mut self, a: &Value, b: &Value) -> bool {
        if self.read <= PLAIN_PAIRS {
            self.read += 1;
            return false;
        }
        matches!((address(a), address(b)), (Some(a), Some(b)) if self.pairs.contains_key(&(a, b)))
    }

    pub(crate) fn keep(&mut self, a: &Value, b: &Value) {
        if self.read > PLAIN_PAIRS
            && let (Some(first), Some(second)) = (address(a), address(b))
            && nested(a)
        {
            self.pairs.insert((first, second), (a.clone(), b.clone()));
        }
    }
}

/// The values that a walk listed, by the value they are of.
#[derive(Default)]
pub(crate) struct Listed {
    read: usize,
    built: HashMap<usize, (Value, Value)>,
}

impl Listed {
    pub(crate) fn get(&mut self, value: &Value) -> Option<Value> {
        self.read += 1;
        let (_, built) = self.built.get(&address(value)?)?;
        Some(built.clone())
    }

    pub(crate) fn keep(&mut self, value: &Value, built: &Value) {
        if self.read > PLAIN
            && let Some(address) = address(value)
        {
            self.built.insert(address, (value.clone(), built.clone()));
        }
    }
}
