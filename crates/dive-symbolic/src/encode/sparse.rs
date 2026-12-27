//! Assigning a function with a changing integer domain. A present key
//! has its own scalar result. An omitted key always writes absence,
//! including on a step that deletes a previously present entry.

use crate::bdd::Bdd;
use crate::dialect;
use crate::error::Error;
use crate::eval::{sparse, structural};
use crate::model::{Bits, Cx, Path};
use crate::pyrepr::Key;
use crate::value::{Atom, SparseFunction, Value};

use super::{require_total, write_scalar};

pub(super) fn sparse_field(
    cx: &mut Cx<'_>,
    layout: &SparseFunction,
    value: &Value,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let assigned = sparse::entries(cx, value)?;
    let absent = Key::Tuple(Vec::new());
    for key in layout.0.keys() {
        if !assigned.0.contains_key(key) {
            let mut inner = path.clone();
            inner.push(key.clone());
            let codes = Atom::from_iter([(absent.clone(), cx.manager.constant(true))]);
            write_scalar(cx, &codes, &inner, guard, out)?;
        }
    }
    for (key, (present, value)) in &assigned.0 {
        let mut inner = path.clone();
        inner.push(key.clone());
        // A snapshot stores the tuple selected by the source state. Keep
        // its length and entries correlated, including the empty tuple,
        // which is a present value distinct from an absent key.
        let whole = structural::whole(cx, value)?;
        let atom = structural::scalar(cx, &whole)?;
        let mut codes = Atom::default();
        for (item, when) in &atom.0 {
            if !item.is_padding() {
                let holds = cx.manager.and(when, present)?;
                if !cx.manager.is_false(&holds) {
                    codes.0.insert(Key::Tuple(vec![item.clone()]), holds);
                }
            }
        }
        let missing = cx.manager.not(present)?;
        let live = cx.manager.any(codes.0.values())?;
        let covered = cx.manager.or(&live, &missing)?;
        require_total(cx, &covered, &inner, guard)?;
        if layout.0.contains_key(key) {
            codes.0.insert(absent.clone(), missing);
            write_scalar(cx, &codes, &inner, guard, out)?;
        } else {
            dialect::layout_escape(
                cx,
                &inner,
                &codes.0,
                guard,
                "assignment outside inferred map domain",
            )?;
        }
    }
    Ok(())
}
