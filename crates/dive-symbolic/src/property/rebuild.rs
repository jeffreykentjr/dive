//! A layout for a manager of its own.
//!
//! A trial over an inferred layout can bind in a new manager, and the layout
//! that it starts from was made in the one before.

use std::rc::Rc;

use crate::bdd::{Bdd, Manager};
use crate::error::{Error, require};
use crate::model::Types;
use crate::pyrepr::Key;
use crate::value::{
    Atom, EmptyProduct, Function, ListedFunction, Members, RecordSpace, Sequence, SparseFunction,
    Value,
};

/// `types` with every condition made by `manager`, for a trial that binds in
/// a manager of its own. One manager cannot use the handles of another.
///
/// # Errors
///
/// A refusal of a layout that depends on the state.
pub(crate) fn rebuilt(manager: &Manager, types: &Types) -> Result<Types, Error> {
    types
        .iter()
        .map(|(var, bound)| Ok((*var, moved(manager, bound)?)))
        .collect()
}

/// One bound of [`rebuilt`], or a value in it.
fn moved(manager: &Manager, value: &Value) -> Result<Value, Error> {
    let inner = |value: &Value| moved(manager, value);
    Ok(match value {
        Value::Bool(holds) => Value::Bool(moved_guard(manager, holds)?),
        Value::Atom(atom) => moved_atom(manager, atom)?.into(),
        Value::Members(set) => moved_members(manager, set)?.into(),
        Value::Function(function) => function
            .0
            .iter()
            .map(|(key, item)| Ok((key.clone(), inner(item)?)))
            .collect::<Result<Function, Error>>()?
            .into(),
        Value::Sparse(map) => {
            let entry = |(key, (present, item)): (&Key, &(Bdd, Value))| {
                let present = moved_guard(manager, present)?;
                Ok((key.clone(), (present, inner(item)?)))
            };
            let entries = map.0.iter().map(entry).collect::<Result<_, Error>>()?;
            Value::Sparse(Rc::new(SparseFunction(entries)))
        }
        Value::SparseSpace(_) | Value::IntegerUpdate(_) => value.clone(),
        Value::FunctionSpace(space) => {
            Value::function_space(inner(&space.domain)?, inner(&space.codomain)?)
        }
        Value::Functions(listed) => {
            let function = |listed: &ListedFunction| {
                Ok(ListedFunction {
                    order: listed.order.clone(),
                    value: inner(&listed.value)?,
                    when: moved_guard(manager, &listed.when)?,
                })
            };
            Value::Functions(listed.iter().map(function).collect::<Result<_, Error>>()?)
        }
        Value::PowerSet(power) => Value::powerset(inner(&power.domain)?),
        Value::RecordSpace(space) => {
            let field = |(name, field): &(Key, Value)| Ok((name.clone(), inner(field)?));
            let fields = space.0.iter().map(field).collect::<Result<_, Error>>()?;
            Value::RecordSpace(Rc::new(RecordSpace(fields)))
        }
        Value::Sequence(sequence) => Sequence {
            len: moved_atom(manager, &sequence.len)?,
            slots: sequence.slots.iter().map(inner).collect::<Result<_, _>>()?,
        }
        .into(),
        Value::SeqSpace(space) => Value::seq_space(space.capacity, inner(&space.element)?),
    })
}

fn moved_atom(manager: &Manager, atom: &Atom) -> Result<Atom, Error> {
    let code = |(key, when): (&Key, &Bdd)| Ok((key.clone(), moved_guard(manager, when)?));
    atom.0.iter().map(code).collect()
}

fn moved_members(manager: &Manager, set: &Members) -> Result<Members, Error> {
    let member = |(key, when): (&Key, &Bdd)| Ok((key.clone(), moved_guard(manager, when)?));
    let product = |(when, product): &(Bdd, EmptyProduct)| {
        let factor = |factor: &Rc<Members>| moved_members(manager, factor).map(Rc::new);
        let factors = product.factors.iter().map(factor);
        let product = EmptyProduct {
            fields: product.fields.clone(),
            factors: factors.collect::<Result<_, Error>>()?,
        };
        Ok((moved_guard(manager, when)?, product))
    };
    let tuple = set.tuple_required.as_ref();
    Ok(Members {
        items: set.items.iter().map(member).collect::<Result<_, Error>>()?,
        enumeration: set.enumeration,
        tuple_required: tuple.map(|when| moved_guard(manager, when)).transpose()?,
        empty_products: set
            .empty_products
            .iter()
            .map(product)
            .collect::<Result<_, Error>>()?,
    })
}

/// A constant is known in any manager.
fn moved_guard(manager: &Manager, guard: &Bdd) -> Result<Bdd, Error> {
    let holds = manager.is_true(guard);
    require(
        holds || manager.is_false(guard),
        "inferred layout that depends on the state",
    )?;
    Ok(manager.constant(holds))
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use dive_ir::VarId;

    use super::{moved_members, rebuilt};
    use crate::bdd::{Bit, Manager};
    use crate::limits::Limits;
    use crate::model::Types;
    use crate::pyrepr::Key;
    use crate::value::{
        Atom, EmptyProduct, Enumeration, Function, ListedFunction, Members, RecordSpace, Sequence,
        SparseFunction, SparseSpace, Value,
    };

    type Checked = Result<(), crate::Error>;

    fn key(name: &str) -> Key {
        Key::Str(name.to_owned())
    }

    fn members(manager: &Manager) -> Members {
        let (yes, no) = (manager.constant(true), manager.constant(false));
        let mut set = Members::new(
            [(key("a"), yes.clone()), (key("b"), no.clone())],
            Enumeration::Unique,
        );
        let factor = Members::new([(key("c"), yes.clone())], Enumeration::Reducible);
        set.tuple_required = Some(no);
        set.empty_products = vec![(
            yes,
            EmptyProduct {
                fields: None,
                factors: [Rc::new(factor)].into(),
            },
        )];
        set
    }

    /// A value of each kind, made in `manager`.
    fn kinds(manager: &Manager) -> Types {
        let yes = manager.constant(true);
        let set = || Value::from(members(manager));
        let atom = || [(key("a"), yes.clone())].into_iter().collect::<Atom>();
        let function = || Value::from([(key("x"), set())].into_iter().collect::<Function>());
        let values = [
            Value::Bool(yes.clone()),
            atom().into(),
            set(),
            function(),
            Value::Sparse(Rc::new(SparseFunction(
                [(key("x"), (yes.clone(), set()))].into_iter().collect(),
            ))),
            Value::SparseSpace(Rc::new(SparseSpace(
                [(key("x"), vec![key("a")])].into_iter().collect(),
            ))),
            Value::function_space(set(), Value::powerset(set())),
            Value::Functions(
                [ListedFunction {
                    order: key("x"),
                    value: function(),
                    when: yes.clone(),
                }]
                .into(),
            ),
            Value::powerset(set()),
            Value::RecordSpace(Rc::new(RecordSpace(vec![(
                key("x"),
                Value::powerset(set()),
            )]))),
            Value::from(Sequence {
                len: atom(),
                slots: vec![set()],
            }),
            Value::seq_space(2, set()),
        ];
        (0..).map(VarId).zip(values).collect()
    }

    /// Handles of two managers are never equal, so what is equal to the same
    /// layout made in the new manager has no handle of the old one.
    #[test]
    fn a_layout_of_each_kind_moves_to_a_new_manager() -> Checked {
        let limits = Limits::default();
        let (old, mut new) = (Manager::new(&limits)?, Manager::new(&limits)?);
        let before = kinds(&old);
        let wanted = kinds(&new);
        let after = rebuilt(&new, &before)?;
        assert_eq!(after.len(), wanted.len());
        for (var, value) in wanted.iter() {
            assert_eq!(after.get(var), Some(value));
            let listed = matches!(value, Value::SparseSpace(_));
            assert_eq!(before.get(var) == Some(value), listed, "{value:?}");
        }
        // Equality of sets passes over these.
        let set = moved_members(&new, &members(&old))?;
        assert_eq!(set.enumeration, Enumeration::Unique);
        assert_eq!(set.tuple_required, Some(new.constant(false)));
        let [(when, product)] = set.empty_products.as_slice() else {
            return Err(crate::Error::Bug("a lost product".to_owned()));
        };
        let bit = new.current(Bit(0))?;
        assert_eq!(new.and(when, &bit)?, bit);
        assert_eq!(product.factors[0].enumeration, Enumeration::Reducible);
        assert_eq!(product.factors[0].items.get(&key("c")), Some(when));
        Ok(())
    }

    #[test]
    fn a_layout_that_depends_on_the_state_is_refused() -> Checked {
        let limits = Limits::default();
        let (mut old, new) = (Manager::new(&limits)?, Manager::new(&limits)?);
        let bit = old.current(Bit(0))?;
        let set = Members::new([(key("a"), bit)], Enumeration::Unique);
        let types = [(VarId(0), Value::powerset(set.into()))]
            .into_iter()
            .collect();
        let refused = rebuilt(&new, &types);
        assert!(
            matches!(&refused, Err(error) if error.is_unsupported()),
            "{refused:?}"
        );
        Ok(())
    }
}
