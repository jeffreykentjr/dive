//! `Json!ToJson`: TLC's `tlc2.module.Json.getNode` with Gson's compact
//! form, on the argument converted to a reference value. The reference is
//! `dive-eval`'s `json` module, which this follows case by case: under TLC's
//! value order an object of two or more keys, or a key holding a record of
//! two or more fields, refuses, since TLC writes keys in an insertion order
//! a normalized value does not keep; an infinite or symbolic set refuses.

use dive_ir::StdOp;
use dive_value::json::{json_string, to_tlc_json};
use dive_value::print::to_tlc_string;
use dive_value::{Ctx, SetKind, Value, ValueOrder};

use super::{arg, refuse};
use crate::eval::Machine;
use crate::{Error, Handle};

/// Nesting deeper than this refuses rather than recursing further: the
/// value layer's bound for recursive algorithms.
const MAX_DEPTH: usize = dive_value::MAX_DEPTH as usize;

pub(super) fn implements(op: StdOp) -> bool {
    op == StdOp::JsonToJson
}

pub(super) fn call(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    let Some(p) = m.heap.store().printer().cloned() else {
        return Err(refuse(op, "without the model's names (M1 core)"));
    };
    let value = crate::print::to_value(
        &mut m.heap,
        &p.names,
        arg(args, 0)?,
        p.ctx,
        crate::print::Conversion::Report,
    )
    .map_err(Error::unsupported)?;
    let value = if m.heap.store().semantics().tlc_comparisons {
        value
    } else {
        dive_value::print::empty_string_as_sequence(&value, p.ctx).map_err(|e| value_error(&e))?
    };
    let text = node(&value, p.ctx, 0)?;
    m.heap.string(&text)
}

fn unsupported(why: &str) -> Error {
    refuse(StdOp::JsonToJson, why)
}

fn deeper(depth: usize) -> Result<usize, Error> {
    if depth >= MAX_DEPTH {
        return Err(unsupported("a value nested too deeply"));
    }
    Ok(depth + 1)
}

fn value_error(error: &dive_value::ValueError) -> Error {
    unsupported(&error.to_string())
}

fn node(value: &Value, ctx: Ctx, depth: usize) -> Result<String, Error> {
    let depth = deeper(depth)?;
    match value {
        Value::Bool(_) | Value::Int(_) | Value::BigInt(_) | Value::Str(_) | Value::Model(_) => {
            to_tlc_json(value, ctx).map_err(|e| value_error(&e))
        }
        Value::Fcn(function) => {
            if let Some(sequence) = function.as_tuple() {
                let nodes = sequence
                    .iter()
                    .map(|item| node(item, ctx, depth))
                    .collect::<Result<Vec<_>, _>>()?;
                return Ok(format!("[{}]", nodes.join(",")));
            }
            if ctx.order == ValueOrder::Tlc && function.len() >= 2 {
                return Err(unsupported(
                    "history-dependent object order with two or more keys",
                ));
            }
            for (domain, _) in function.iter() {
                domain_guard(&domain, ctx, depth)?;
            }
            let mut pairs: Vec<_> = function.iter().collect();
            pairs.sort_by(|left, right| left.0.cmp_with(&right.0, ctx.order));
            let mut nodes = Vec::with_capacity(pairs.len());
            let mut keys = std::collections::BTreeSet::new();
            for (domain, item) in pairs {
                let key = match domain {
                    Value::Str(atom) => atom.as_str().to_owned(),
                    other => to_tlc_string(&other, ctx).map_err(|e| value_error(&e))?,
                };
                // TLC's Gson object keeps one entry per key, with a value
                // that depends on the domain's order: refuse instead.
                if !keys.insert(key.clone()) {
                    return Err(unsupported(&format!(
                        "two domain elements with the same JSON key {}",
                        json_string(&key)
                    )));
                }
                nodes.push(format!("{}:{}", json_string(&key), node(item, ctx, depth)?));
            }
            Ok(format!("{{{}}}", nodes.join(",")))
        }
        Value::Set(set) => {
            if matches!(
                set.kind(),
                SetKind::Nat | SetKind::Int | SetKind::Strings | SetKind::Seq
            ) {
                return Err(unsupported("infinite or symbolic set conversion"));
            }
            let elements = set
                .elements(ctx)
                .map_err(|e| unsupported(&format!("set conversion: {e}")))?;
            let mut elements = elements.to_vec();
            if set.order() != ctx.order {
                elements.sort_by(|left, right| left.cmp_with(right, ctx.order));
            }
            let nodes = elements
                .iter()
                .map(|item| node(item, ctx, depth))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!("[{}]", nodes.join(",")))
        }
    }
}

/// `dive-eval`'s domain guard: a key's printed form must be bounded and,
/// under TLC's order, independent of insertion history.
fn domain_guard(value: &Value, ctx: Ctx, depth: usize) -> Result<(), Error> {
    let depth = deeper(depth)?;
    match value {
        Value::Fcn(function) => {
            if let Some(sequence) = function.as_tuple() {
                for item in sequence {
                    domain_guard(item, ctx, depth)?;
                }
            } else {
                if ctx.order == ValueOrder::Tlc
                    && function.as_record().is_some_and(|fields| fields.len() >= 2)
                {
                    return Err(unsupported(
                        "history-sensitive compound object domain containing a multi-field record",
                    ));
                }
                for (domain, item) in function.iter() {
                    domain_guard(&domain, ctx, depth)?;
                    domain_guard(item, ctx, depth)?;
                }
            }
        }
        Value::Set(set) => {
            if let Some(elements) = set.stored_elements() {
                for item in elements {
                    domain_guard(item, ctx, depth)?;
                }
            } else if !matches!(
                set.kind(),
                SetKind::Interval | SetKind::Nat | SetKind::Int | SetKind::Strings
            ) {
                return Err(unsupported(
                    "symbolic or deferred domain-set printing is not bounded",
                ));
            }
        }
        _ => {}
    }
    Ok(())
}
