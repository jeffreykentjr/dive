//! Sets that membership reads point by point, reached through a name or
//! built from others: `Msgs == Seq(Msg)` then `q \in Msgs`, the same with
//! `LET`, `Seq(S) \cup T` and `[a : Seq(S)]`.

use dive_ir::{DefScope, Expr, ExprId, Field, OpRef};

use crate::bdd::Bdd;
use crate::error::Error;
use crate::eval;
use crate::eval::comprehension::let_scope;
use crate::model::{Assigned, Cx, Env, Lazy};
use crate::ops;
use crate::pyrepr::Key;
use crate::value::Value;

/// The refusal of a value TLC cannot test for membership in a set of
/// records.
const NOT_A_RECORD: &str = "record set membership of a value that is not a record";

/// The body and frame a name stands for, when membership in it is read
/// point by point: a definition, an operator application, a `LET` value
/// read where it is used or the body of a `LET`.
///
/// # Errors
///
/// Those of the operator's arguments and of [`eval::core::by_member`].
pub fn follow(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<(ExprId, Env)>, Error> {
    if !named_by_member(cx, set, Some(env))? {
        return Ok(None);
    }
    match &eval::node(cx.ir, set)?.expr {
        Expr::Def(def) => eval::core::call(cx, *def, &[], env, assigned).map(Some),
        Expr::Apply {
            callee: OpRef::Def(def),
            args,
        } => eval::core::call(cx, *def, args, env, assigned).map(Some),
        Expr::Local(local) => Ok(env
            .frame(local.up)
            .and_then(|frame| frame.lazy(local.slot))
            .map(|lazy| (lazy.body, lazy.env.clone()))),
        // `Entry == LET Plain == [a : Nat] IN Plain \cup [b : {1}]`.
        Expr::Let { defs, body } => Ok(Some((*body, let_scope(cx, defs, env, assigned)?))),
        _ => Ok(None),
    }
}

/// Whether `set` is a name for a set that membership reads point by point.
/// `env` is the frame `set` stands in, or `None` inside the body of a
/// definition that is not yet applied.
///
/// # Errors
///
/// A malformed specification.
pub fn named_by_member(cx: &Cx<'_>, set: ExprId, env: Option<&Env>) -> Result<bool, Error> {
    match &eval::node(cx.ir, set)?.expr {
        Expr::Def(def)
        | Expr::Apply {
            callee: OpRef::Def(def),
            ..
        } => {
            let definition = cx.ir.def(*def);
            if definition.recursive || cx.model.overrides.contains_key(def) {
                return Ok(false);
            }
            eval::core::by_member(cx, definition.body, None)
        }
        Expr::Local(local) => match env
            .and_then(|env| env.frame(local.up))
            .and_then(|frame| frame.lazy(local.slot))
        {
            Some(lazy) => eval::core::by_member(cx, lazy.body, Some(&lazy.env)),
            None => Ok(false),
        },
        Expr::Let { defs, body } => {
            // Only names are looked up here, so nothing is evaluated.
            let mut scope = env.cloned().unwrap_or_default();
            for &def in &**defs {
                let definition = cx.ir.def(def);
                if let DefScope::LetValue { slot, .. } = definition.scope
                    && definition.params.is_empty()
                    && !definition.recursive
                {
                    let lazy = Lazy::new(definition.body, scope.clone());
                    scope.locals.remove(&slot);
                    scope.bind_lazy(slot, lazy);
                }
            }
            eval::core::by_member(cx, *body, Some(&scope))
        }
        _ => Ok(false),
    }
}

/// Whether `value` is in the set of records `fields` describes, `field`
/// deciding membership of one value in one field's set. The fields are read
/// in alphabetical order, only while the earlier ones are in their sets; TLC
/// reads them in the order its names were interned, so the two can differ in
/// which field fails (D-062). A model value is no record; a typed model
/// value and any other value that is not a record fail as TLC fails.
///
/// # Errors
///
/// A refusal where TLC reaches such a value, those of `field`, and a stop.
pub fn record_membership<'a>(
    cx: &mut Cx<'a>,
    value: &Value,
    fields: &[Field],
    field: &mut dyn FnMut(&mut Cx<'a>, &Value, ExprId) -> Result<Bdd, Error>,
) -> Result<Bdd, Error> {
    let mut sorted: Vec<&Field> = fields.iter().collect();
    sorted.sort_by(|left, right| left.name.cmp(&right.name));
    let mut inside = cx.manager.constant(false);
    match value {
        Value::Function(function) => {
            let same_names = function.0.keys().len() == sorted.len()
                && sorted
                    .iter()
                    .all(|wanted| function.0.get(&Key::Str(wanted.name.to_string())).is_some());
            if same_names {
                let mut holds = cx.manager.constant(true);
                for wanted in sorted {
                    if cx.manager.is_false(&holds) {
                        break;
                    }
                    let Some(item) = function.0.get(&Key::Str(wanted.name.to_string())) else {
                        return Err(Error::Bug("a record lost a field".to_owned()));
                    };
                    let term = ops::narrowed(cx, &holds, |cx| field(cx, item, wanted.value))?;
                    holds = cx.manager.and(&holds, &term)?;
                }
                inside = holds;
            }
        }
        Value::Atom(atom) => {
            for (key, guard) in atom.0.iter() {
                if key.is_padding() || cx.manager.is_false(guard) {
                    continue;
                }
                match key {
                    Key::Record(items) => {
                        if items.len() != sorted.len()
                            || items.iter().zip(&sorted).any(|(a, b)| *a.0 != *b.name)
                        {
                            continue;
                        }
                        let mut holds = guard.clone();
                        for ((_, item), wanted) in items.iter().zip(&sorted) {
                            if cx.manager.is_false(&holds) {
                                break;
                            }
                            let item = ops::bound_value(cx, item)?;
                            let term =
                                ops::narrowed(cx, &holds, |cx| field(cx, &item, wanted.value))?;
                            holds = cx.manager.and(&holds, &term)?;
                        }
                        inside = cx.manager.or(&inside, &holds)?;
                    }
                    Key::Model(name) if ops::model_type(name).is_none() => {}
                    _ => ops::partial(cx, guard, NOT_A_RECORD)?,
                }
            }
        }
        _ => {
            let anywhere = cx.manager.constant(true);
            ops::partial(cx, &anywhere, NOT_A_RECORD)?;
        }
    }
    Ok(inside)
}
