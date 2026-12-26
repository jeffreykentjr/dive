//! Configured values.

use super::{atom, boolean_atom, integer, key};
use crate::error::{Error, require, require_index_permutation};
use crate::model::Cx;
use crate::ordered::OrderedMap;
use crate::pyjson;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Function, Members, Value};

/// The value of a configured constant or override, from its trace value
/// form. The bind reads the document's constants through
/// [`dialect::constant`](crate::dialect::constant).
///
/// # Errors
///
/// A refusal of a value outside Booleans, integers in the profile's
/// range, strings, model values, finite sets of those, and
/// functions from those to such values (written `{"fcn": ...}`, or
/// `{"record": ...}` on strings), and tuples of scalars (`{"seq": ...}`).
pub fn literal(cx: &mut Cx<'_>, value: &serde_json::Value) -> Result<Value, Error> {
    use serde_json::Value as J;
    // A JSON integer or `{"int": "<digits>"}`; a number written as a float
    // is not a value.
    if let Some(number) = pyjson::read_integer(value)? {
        let key = integer(&number, cx.model.doc.profile)?;
        return atom(cx, &key);
    }
    match value {
        J::Bool(truth) => Ok(Value::Bool(cx.manager.constant(*truth))),
        J::String(text) => atom(cx, &Key::Str(text.clone())),
        J::Object(fields) => {
            let mut entries = fields.iter();
            match (entries.next(), entries.next()) {
                (Some((tag, J::String(name))), None) if tag == "model" => {
                    atom(cx, &Key::Model(name.clone()))
                }
                (Some((tag, J::Array(members))), None) if tag == "set" => {
                    let truth = cx.manager.constant(true);
                    let mut items = OrderedMap::new();
                    for member in members {
                        let member = cx.nested(|cx| literal(cx, member))?;
                        items.insert(key(cx, &member)?, truth.clone());
                    }
                    if items.keys().any(super::typed_model) {
                        super::comparable([items.keys()])?;
                    }
                    Ok(Members {
                        items,
                        enumeration: Enumeration::Reducible,
                        tuple_required: None,
                    }
                    .into())
                }
                // Core writes a function whose domain is all strings as a
                // record. TLC does not tell the two apart; the evaluators
                // apply it as a function on its field names.
                (Some((tag, J::Object(fields))), None) if tag == "record" => {
                    let mut out = OrderedMap::new();
                    for (name, member) in fields {
                        let member = cx.nested(|cx| literal(cx, member))?;
                        out.insert(Key::Str(name.clone()), member);
                    }
                    if out.keys().any(super::typed_model) {
                        super::comparable([out.keys()])?;
                    }
                    Ok(Function(out).into())
                }
                (Some((tag, J::Array(pairs))), None) if tag == "fcn" => {
                    let mut shaped = Vec::with_capacity(pairs.len());
                    for pair in pairs {
                        let Some([argument, member]) = pair.as_array().map(Vec::as_slice) else {
                            return Err(Error::refusal("unsupported configuration value"));
                        };
                        shaped.push((argument, member));
                    }
                    let mut out = OrderedMap::new();
                    for (argument, member) in shaped {
                        let argument = cx.nested(|cx| literal(cx, argument))?;
                        let argument = key(cx, &argument)?;
                        let member = cx.nested(|cx| literal(cx, member))?;
                        out.insert(argument, member);
                    }
                    if out.keys().any(super::typed_model) {
                        super::comparable([out.keys()])?;
                    }
                    Ok(Function(out).into())
                }
                (Some((tag, J::Array(components))), None) if tag == "seq" => {
                    require_index_permutation(
                        cx.model.doc.symmetry.is_none(),
                        "symmetry on tuple-valued finite domains",
                    )?;
                    let mut keys = Vec::with_capacity(components.len());
                    for component in components {
                        let mut component = cx.nested(|cx| literal(cx, component))?;
                        if let Value::Bool(truth) = &component {
                            component = boolean_atom(cx, truth)?;
                        }
                        require(
                            matches!(component, Value::Atom(_)),
                            "tuple components must have finite scalar values",
                        )?;
                        keys.push(key(cx, &component)?);
                    }
                    atom(cx, &Key::Tuple(keys))
                }
                (Some((tag, _)), None)
                    if ["model", "set", "record", "fcn", "seq"].contains(&tag.as_str()) =>
                {
                    Err(Error::refusal("unsupported configuration value"))
                }
                _ => Err(Error::refusal(
                    "configured value outside model-value or finite set fragment",
                )),
            }
        }
        J::Null | J::Number(_) | J::Array(_) => {
            Err(Error::refusal("unsupported configuration value"))
        }
    }
}
