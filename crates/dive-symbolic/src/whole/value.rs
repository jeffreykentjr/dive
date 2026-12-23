//! Whole values: one finite alphabet per state variable.
//!
//! Where the bit-level layout refuses a model, a variable can be encoded
//! as one scalar over the values it can take. A value here is a Python
//! value of `finite_values.py`: an integer, a string, a finite set or a
//! record. [`Ord`] is the engine's `order`: integers, then records, then
//! sets, then strings (the order of the Python type names), each compared
//! by its contents. A set keeps its members in that order and a record its
//! fields by name, so two equal values have one representation.
//!
//! [`infer_alphabets`] finds each variable's alphabet from the layout
//! invariant, the `SetEnum` of variables it depends on, and the constant
//! equalities and memberships that bound `Init`.
//!
//! Ported from `scripts/symbolic/finite_values.py` (`as_set`,
//! `union_members`, `powerset`, `order`, `infer_alphabets`).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind, QuantKind};
use num_bigint::BigInt;

use super::eval;
use super::search::State;
use crate::error::{Error, require};
use crate::ordered::OrderedMap;
use crate::pyjson::{self, Json};

/// The largest set whose subsets the model enumerates.
pub const MAX_POWERSET: usize = 16;

/// The largest record set the model enumerates.
pub const MAX_RECORDS: usize = 65_536;

/// One whole value.
///
/// ```
/// use dive_symbolic::whole::value::WValue;
///
/// let set = WValue::set(vec![WValue::from("b"), WValue::from(2), WValue::from("a")]);
/// // Integers come before strings, strings by code point.
/// assert_eq!(set, WValue::set(vec![WValue::from(2), WValue::from("a"), WValue::from("b")]));
/// assert!(WValue::from(7) < WValue::record(vec![("f".into(), WValue::from(0))]));
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum WValue {
    /// An integer.
    Int(BigInt),
    /// A string.
    Str(Rc<str>),
    /// A finite set, members in [`Ord`] order without repeats.
    Set(Rc<[WValue]>),
    /// A record, fields sorted by name.
    Record(Rc<[(Rc<str>, WValue)]>),
}

impl WValue {
    /// The set of `items`.
    #[must_use]
    pub fn set(mut items: Vec<WValue>) -> Self {
        items.sort();
        items.dedup();
        Self::Set(items.into())
    }

    /// The record with these fields: Python's `tuple(sorted(zip(fields,
    /// values)))`.
    #[must_use]
    pub fn record(mut fields: Vec<(Rc<str>, WValue)>) -> Self {
        fields.sort();
        Self::Record(fields.into())
    }

    /// The members of a set.
    #[must_use]
    pub fn members(&self) -> Option<&[WValue]> {
        match self {
            Self::Set(items) => Some(items),
            _ => None,
        }
    }

    /// Whether `item` is a member of this set; `false` for any other value.
    #[must_use]
    pub fn contains(&self, item: &WValue) -> bool {
        self.members()
            .is_some_and(|items| items.binary_search(item).is_ok())
    }

    /// The value of field `name` of a record: the last one, as Python's
    /// `dict(record)` keeps it.
    #[must_use]
    pub fn field(&self, name: &str) -> Option<&WValue> {
        match self {
            Self::Record(fields) => fields
                .iter()
                .rev()
                .find(|(field, _)| &**field == name)
                .map(|(_, value)| value),
            _ => None,
        }
    }

    fn rank(&self) -> u8 {
        // The Python type names: int < str's tuple, ordered as strings.
        match self {
            Self::Int(_) => 0,
            Self::Record(_) => 1,
            Self::Set(_) => 2,
            Self::Str(_) => 3,
        }
    }

    /// The protocol's form of `order(value)`: `[tag, payload]` lists with
    /// tags `int`, `str`, `record` and `set`.
    #[must_use]
    pub fn plain(&self) -> Json {
        match self {
            Self::Int(value) => Json::Array(vec![Json::from("int"), Json::Int(value.clone())]),
            Self::Str(text) => Json::Array(vec![Json::from("str"), Json::from(&**text)]),
            Self::Set(items) => Json::Array(vec![
                Json::from("set"),
                Json::Array(items.iter().map(Self::plain).collect()),
            ]),
            Self::Record(fields) => Json::Array(vec![
                Json::from("record"),
                Json::Array(
                    fields
                        .iter()
                        .map(|(name, value)| Json::Array(vec![Json::from(&**name), value.plain()]))
                        .collect(),
                ),
            ]),
        }
    }

    /// The trace form of the value: `decode`'s `concrete`. A set is
    /// `{"set": [...]}`, a record `{"record": {...}}`, an integer or a
    /// string itself.
    #[must_use]
    pub fn concrete(&self) -> Json {
        match self {
            Self::Int(value) => pyjson::integer(value),
            Self::Str(text) => Json::from(&**text),
            Self::Set(items) => Json::object([(
                "set",
                Json::Array(items.iter().map(Self::concrete).collect()),
            )]),
            Self::Record(fields) => {
                let mut record = OrderedMap::new();
                for (name, value) in fields.iter() {
                    record.insert(name.to_string(), value.concrete());
                }
                Json::object([("record", Json::Object(record))])
            }
        }
    }
}

impl From<i64> for WValue {
    fn from(value: i64) -> Self {
        Self::Int(value.into())
    }
}

impl From<&str> for WValue {
    fn from(text: &str) -> Self {
        Self::Str(text.into())
    }
}

impl Ord for WValue {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Int(left), Self::Int(right)) => left.cmp(right),
            (Self::Str(left), Self::Str(right)) => left.cmp(right),
            (Self::Set(left), Self::Set(right)) => left.cmp(right),
            (Self::Record(left), Self::Record(right)) => left.cmp(right),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for WValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `comparable`: the kinds seen so far at each position of the values
/// admitted, the value itself, a record field or a set element.
///
/// TLC rejects a comparison between an integer, a string, a set and a
/// record, so the whole-values model refuses one under the rule of the
/// bit-level [`crate::ops::Comparison`].
///
/// ```
/// use dive_symbolic::whole::value::{Comparison, WValue};
///
/// let mut seen = Comparison::default();
/// seen.admit(&[WValue::from(0), WValue::from(1)])?;
/// let mixed = seen.admit(&[WValue::from("a")]);
/// assert!(mixed.is_err_and(|error| error.to_string() == "incomparable finite values"));
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
#[derive(Default)]
pub struct Comparison {
    kinds: BTreeMap<Vec<Rc<str>>, u8>,
}

impl Comparison {
    /// Admits `values` beside the ones seen so far.
    ///
    /// # Errors
    ///
    /// The refusal `incomparable finite values` when two values of
    /// different kinds meet at one position.
    pub fn admit<'a>(&mut self, values: impl IntoIterator<Item = &'a WValue>) -> Result<(), Error> {
        let element: Rc<str> = Rc::from("element");
        for value in values {
            let mut pending = vec![(value, Vec::new())];
            while let Some((value, path)) = pending.pop() {
                let kind = match value {
                    WValue::Int(_) => 0,
                    WValue::Str(_) => 1,
                    WValue::Set(_) => 2,
                    WValue::Record(_) => 3,
                };
                let seen = *self.kinds.entry(path.clone()).or_insert(kind);
                require(seen == kind, "incomparable finite values")?;
                match value {
                    WValue::Record(fields) => {
                        for (field, member) in fields.iter() {
                            let mut inner = path.clone();
                            inner.push(field.clone());
                            pending.push((member, inner));
                        }
                    }
                    WValue::Set(members) => {
                        for member in members.iter() {
                            let mut inner = path.clone();
                            inner.push(element.clone());
                            pending.push((member, inner));
                        }
                    }
                    WValue::Int(_) | WValue::Str(_) => {}
                }
            }
        }
        Ok(())
    }

    /// Admits the members of each set among `values`.
    ///
    /// # Errors
    ///
    /// As [`Comparison::admit`].
    pub fn admit_members<'a>(
        &mut self,
        values: impl IntoIterator<Item = &'a WValue>,
    ) -> Result<(), Error> {
        for value in values {
            if let Some(members) = value.members() {
                self.admit(members)?;
            }
        }
        Ok(())
    }
}

/// `as_set`: the members of `value`.
///
/// # Errors
///
/// The refusal `expected a finite set`.
pub fn as_set(value: &WValue) -> Result<&[WValue], Error> {
    value
        .members()
        .ok_or_else(|| Error::refusal("expected a finite set"))
}

/// `union_members`: the union of the members of `sets`.
///
/// # Errors
///
/// The refusal `expected a finite set` for a value or member that is not
/// a set.
pub fn union_members(sets: &WValue) -> Result<WValue, Error> {
    let mut union = Vec::new();
    for member in as_set(sets)? {
        union.extend(as_set(member)?.iter().cloned());
    }
    Ok(WValue::set(union))
}

/// `left - right` of two sets.
///
/// # Errors
///
/// The refusal `expected a finite set`.
pub fn set_minus(left: &WValue, right: &WValue) -> Result<WValue, Error> {
    let items = as_set(left)?;
    as_set(right)?;
    Ok(WValue::set(
        items
            .iter()
            .filter(|item| !right.contains(item))
            .cloned()
            .collect(),
    ))
}

/// `left & right` of two sets.
///
/// # Errors
///
/// The refusal `expected a finite set`.
pub fn cap(left: &WValue, right: &WValue) -> Result<WValue, Error> {
    let items = as_set(left)?;
    as_set(right)?;
    Ok(WValue::set(
        items
            .iter()
            .filter(|item| right.contains(item))
            .cloned()
            .collect(),
    ))
}

/// Whether every member of the set `left` is in the set `right`.
#[must_use]
pub fn subset(left: &WValue, right: &WValue) -> bool {
    left.members()
        .is_some_and(|items| items.iter().all(|item| right.contains(item)))
}

/// Every subset of `domain`.
///
/// # Errors
///
/// The refusals `SUBSET of a non-set` and `whole-value powerset exceeds
/// 65536 members`.
///
/// ```
/// use dive_symbolic::whole::value::{WValue, powerset};
///
/// let two = WValue::set(vec![WValue::from(0), WValue::from(1)]);
/// let subsets = powerset(&two)?;
/// assert_eq!(subsets.members().map(<[WValue]>::len), Some(4));
/// assert!(subsets.contains(&WValue::set(Vec::new())));
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
pub fn powerset(domain: &WValue) -> Result<WValue, Error> {
    let items = domain
        .members()
        .ok_or_else(|| Error::refusal("SUBSET of a non-set"))?;
    require(
        items.len() <= MAX_POWERSET,
        "whole-value powerset exceeds 65536 members",
    )?;
    let mut subsets = Vec::with_capacity(1 << items.len());
    for mask in 0_u32..(1 << items.len()) {
        let members: Vec<WValue> = items
            .iter()
            .enumerate()
            .filter(|(position, _)| mask >> position & 1 == 1)
            .map(|(_, item)| item.clone())
            .collect();
        // A subset of an ordered set is ordered.
        subsets.push(WValue::Set(Rc::from(members)));
    }
    Ok(WValue::set(subsets))
}

/// The conjuncts of `expr`: the expression itself, then those of a
/// definition's body or of each item of a conjunction, in pre-order. Every
/// definition on the way is checked ([`eval::node`]).
///
/// # Errors
///
/// The refusal of a definition the model does not take.
pub fn conjuncts(model: &State, expr: ExprId) -> Result<Vec<ExprId>, Error> {
    let mut found = Vec::new();
    walk_conjuncts(model, expr, &mut |_, expr| {
        found.push(expr);
        Ok(())
    })?;
    Ok(found)
}

/// Visits the conjuncts of `expr` in pre-order, `visit` before the
/// conjuncts below: Python's lazy generator with its consumer.
fn walk_conjuncts(
    model: &State,
    expr: ExprId,
    visit: &mut dyn FnMut(&State, ExprId) -> Result<(), Error>,
) -> Result<(), Error> {
    let ir = std::sync::Arc::clone(&model.ir);
    let mut stack = vec![expr];
    while let Some(expr) = stack.pop() {
        model.limits.check()?;
        visit(model, expr)?;
        match eval::node(&ir, expr)? {
            Expr::Def(def) => stack.push(ir.def(*def).body),
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => stack.extend(items.iter().rev().copied()),
            _ => {}
        }
    }
    Ok(())
}

/// `infer_alphabets`: the alphabet of each state variable, sorted, by
/// variable in the order the layout first names them.
///
/// # Errors
///
/// The refusals of `finite_values.py`'s layout inference, a stop, or an
/// evaluation's refusal.
#[allow(
    clippy::too_many_lines,
    reason = "one function, step for step with finite_values.py's infer_alphabets"
)]
pub fn infer_alphabets(model: &mut State) -> Result<OrderedMap<usize, Vec<WValue>>, Error> {
    let ir = std::sync::Arc::clone(&model.ir);
    let init = model.doc.init;
    let initial_terms: BTreeSet<ExprId> = conjuncts(model, init)?.into_iter().collect();
    let layout = model.layout_expr;
    require(
        initial_terms.contains(&layout),
        "finite layout is not required by Init",
    )?;
    let mut domains: OrderedMap<usize, Vec<WValue>> = OrderedMap::new();
    let mut dependent: OrderedMap<usize, Vec<usize>> = OrderedMap::new();
    let mut terms = Vec::new();
    // The generator's consumer refuses a junction before the generator
    // walks below it, so the walk stops at the consumer's first refusal.
    let walked = walk_conjuncts(model, layout, &mut |_, expr| {
        terms.push(expr);
        match eval::node(&ir, expr)? {
            Expr::Junction { kind, .. } => require(
                *kind == JunctionKind::And,
                "expected conjunctive finite layout",
            ),
            _ => Ok(()),
        }
    });
    // The terms are processed in walk order; a refusal of the walk comes
    // after the terms before it.
    for expr in terms {
        model.limits.check()?;
        let node = eval::node(&ir, expr)?;
        match node {
            Expr::Junction { .. } | Expr::Def(_) => {}
            Expr::Quant { kind, bounds, body } => {
                require(*kind == QuantKind::Exists, "unrecognized quantified domain")?;
                let Expr::Builtin {
                    op: BuiltinOp::Eq,
                    args,
                } = eval::node(&ir, *body)?
                else {
                    return Err(Error::refusal("expected singleton equality"));
                };
                let (left, right) = eval::two(args)?;
                let mut domain = Vec::new();
                for (guard, scope) in eval::bindings_for(model, bounds, &eval::Env::new())? {
                    require(
                        model.manager.is_true(&guard),
                        "nonconstant quantified domain",
                    )?;
                    domain.push(eval::ground(model, right, &scope)?);
                }
                require(!domain.is_empty(), "empty quantified layout")?;
                let index = eval::variable(&ir, left)?;
                domain.sort();
                domain.dedup();
                domains.insert(index, domain);
            }
            Expr::Builtin {
                op: op @ (BuiltinOp::In | BuiltinOp::Subseteq),
                args,
            } => {
                let (left, right) = eval::two(args)?;
                let index = eval::variable(&ir, left)?;
                let dynamic = match eval::node(&ir, right)? {
                    Expr::SetEnum(children) if !children.is_empty() => {
                        let mut all = true;
                        for &item in children {
                            if !matches!(eval::node(&ir, item)?, Expr::Var { .. }) {
                                all = false;
                                break;
                            }
                        }
                        all.then(|| children.clone())
                    }
                    _ => None,
                };
                if let Some(children) = dynamic {
                    require(*op == BuiltinOp::In, "unsupported dynamic subset domain")?;
                    let sources = children
                        .iter()
                        .map(|&item| eval::variable(&ir, item))
                        .collect::<Result<_, _>>()?;
                    dependent.insert(index, sources);
                } else {
                    let upper = eval::ground(model, right, &eval::Env::new())?;
                    require(upper.members().is_some(), "layout membership in a non-set")?;
                    let domain = if *op == BuiltinOp::Subseteq {
                        powerset(&upper)?
                    } else {
                        upper
                    };
                    domains.insert(index, as_set(&domain)?.to_vec());
                }
            }
            _ => return Err(Error::refusal("unknown finite domain")),
        }
    }
    walked?;
    for (index, sources) in dependent.iter() {
        require(
            sources.iter().all(|source| domains.contains_key(source)),
            "unresolved dependent domain",
        )?;
        let mut union = Vec::new();
        for source in sources {
            if let Some(domain) = domains.get(source) {
                union.extend(domain.iter().cloned());
            }
        }
        union.sort();
        union.dedup();
        domains.insert(*index, union);
    }
    // A mandatory equality to a constant bounds Init even if the layout omits
    // this variable, and so does a mandatory membership in a constant set
    // when there is no such equality. Literal assignments propose extra
    // codes; reachable RHS closure checks every branch.
    let missing: Vec<usize> = (0..model.names.len())
        .filter(|index| !domains.contains_key(index))
        .collect();
    for index in missing {
        let mut literals = Vec::new();
        let mut anchored = false;
        for (position, entry) in ir.nodes().iter().enumerate() {
            model.limits.check()?;
            let Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } = &entry.expr
            else {
                continue;
            };
            let Ok((left, right)) = eval::two(args) else {
                continue;
            };
            let Expr::Var { var, primed } = ir.expr(left) else {
                continue;
            };
            if var.index() != index {
                continue;
            }
            let expr = ExprId(u32::try_from(position).map_err(|_| bug("an expression id"))?);
            let initial = initial_terms.contains(&expr);
            if !(*primed || initial) {
                continue;
            }
            let literal = match ir.expr(right) {
                Expr::Num(digits) => eval::number(digits, model.doc.profile)?,
                Expr::Str(text) => WValue::from(&**text),
                _ if initial && !*primed => match constant(model, right)? {
                    Some(value) => value,
                    None => continue,
                },
                _ => continue,
            };
            literals.push(literal);
            anchored |= !*primed && initial;
        }
        if !anchored && let Some(members) = initial_members(model, &initial_terms, index)? {
            literals.extend(members);
            anchored = true;
        }
        let name = model.names.get(index).cloned().unwrap_or_default();
        require(anchored, &format!("Init does not bound {name}"))?;
        literals.sort();
        literals.dedup();
        domains.insert(index, literals);
    }
    Ok(domains)
}

/// The value of `expr` when it reads no state variable.
fn constant(model: &mut State, expr: ExprId) -> Result<Option<WValue>, Error> {
    match eval::ground(model, expr, &eval::Env::new()) {
        Ok(value) => Ok(Some(value)),
        Err(error) if error.is_unsupported() => Ok(None),
        Err(error) => Err(error),
    }
}

/// The values the variable `index` can start with, from the first mandatory
/// `v \in S` conjunct of `Init` with a constant `S`.
fn initial_members(
    model: &mut State,
    initial_terms: &BTreeSet<ExprId>,
    index: usize,
) -> Result<Option<Vec<WValue>>, Error> {
    let ir = std::sync::Arc::clone(&model.ir);
    for &term in initial_terms {
        model.limits.check()?;
        let Expr::Builtin {
            op: BuiltinOp::In,
            args,
        } = ir.expr(term)
        else {
            continue;
        };
        let Ok((left, right)) = eval::two(args) else {
            continue;
        };
        if !matches!(ir.expr(left), Expr::Var { var, primed: false } if var.index() == index) {
            continue;
        }
        let Some(upper) = constant(model, right)? else {
            continue;
        };
        if upper.members().is_none() {
            continue;
        }
        return Ok(Some(as_set(&upper)?.to_vec()));
    }
    Ok(None)
}

fn bug(what: &str) -> Error {
    Error::Bug(format!("whole-value layout: {what}"))
}
