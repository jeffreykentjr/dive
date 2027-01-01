//! The members of the set in `x' \in S`, in the order the generator tries them.

use num_traits::ToPrimitive;

use super::Sink;
use super::constructive::{Domain, IndexOrder, shuffled};
use crate::eval::Machine;
use crate::heap::{Cursor, Shape};
use crate::{Error, Handle};

/// The members of a finite set: in canonical order, or in the seeded order of
/// constructive generation, which can start at every member.
pub(super) enum Members {
    Canonical(Cursor),
    Seeded(Seeded),
}

/// Every member of a set once, in a seeded order. A set of functions, records,
/// tuples or subsets has one order for each component, so it is not built.
pub(super) struct Seeded {
    source: Source,
    orders: Vec<IndexOrder>,
    /// The components, the one that moves first in front. The order is drawn
    /// for each choice: a member after rejected ones keeps the start of the
    /// components that move last, and no component may always be among them.
    turns: Vec<usize>,
    done: bool,
}

enum Source {
    Indexed(Domain),
    /// One order per component.
    Product(Shape, Vec<Vec<Handle>>),
    /// One order per element of the base: 1 when the subset has it.
    Subsets(Vec<Handle>),
}

impl Machine {
    /// The members of `cursor`, which is at its start, for `sink`.
    pub(super) fn members(
        &mut self,
        cursor: Cursor,
        sink: &mut dyn Sink,
    ) -> Result<Members, Error> {
        if !sink.constructive() {
            return Ok(Members::Canonical(cursor));
        }
        let too_wide = || Error::unsupported("constructive membership cardinality");
        let source = match cursor {
            Cursor::Array { set, .. } => Source::Indexed(Domain::Stored {
                set,
                len: self.heap.view(set).data.len() as u64,
            }),
            Cursor::Range { cur, hi } => Source::Indexed(Domain::Interval {
                low: cur,
                len: u64::try_from((i128::from(hi) - i128::from(cur) + 1).max(0))
                    .map_err(|_| too_wide())?,
            }),
            Cursor::BigRange { cur, hi } => {
                let len = if cur > hi {
                    0
                } else {
                    (hi - &cur + 1u32).to_u64().ok_or_else(too_wide)?
                };
                Source::Indexed(Domain::BigInterval {
                    low: self.heap.int_from_big(&cur),
                    len,
                })
            }
            Cursor::Odometer { shape, comps, .. } => Source::Product(shape, comps),
            Cursor::Subset { elems, .. } => Source::Subsets(elems),
        };
        let sizes: Vec<u64> = match &source {
            Source::Indexed(domain) => vec![domain.len()],
            Source::Product(_, comps) => comps.iter().map(|c| c.len() as u64).collect(),
            Source::Subsets(elems) => vec![2; elems.len()],
        };
        // No draw for an empty set.
        let done = sizes.contains(&0);
        let (mut orders, mut turns) = (Vec::new(), Vec::new());
        if !done {
            for size in sizes {
                self.charge(1)?;
                orders.push(IndexOrder::new(size, sink)?);
            }
            self.charge(orders.len())?;
            turns = shuffled(orders.len(), sink)?;
        }
        Ok(Members::Seeded(Seeded {
            source,
            orders,
            turns,
            done,
        }))
    }

    /// The next member.
    pub(super) fn next_member(&mut self, members: &mut Members) -> Result<Option<Handle>, Error> {
        let seeded = match members {
            Members::Canonical(cursor) => return self.work_next(cursor),
            Members::Seeded(seeded) => seeded,
        };
        self.charge(seeded.orders.len() + 1)?;
        if seeded.done {
            return Ok(None);
        }
        let at = seeded
            .orders
            .iter()
            .map(|order| {
                order
                    .current()
                    .and_then(|index| usize::try_from(index).ok())
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| Error::internal("a seeded order past its end"))?;
        let member = match &seeded.source {
            Source::Indexed(domain) => domain.at(self, at[0] as u64)?,
            Source::Product(shape, comps) => {
                let values: Vec<Handle> = comps.iter().zip(&at).map(|(c, &i)| c[i]).collect();
                match shape {
                    Shape::Tuple => self.heap.tuple(&values),
                    Shape::Fcn(keys) => self.heap.fcn_sorted(keys, &values),
                }
            }
            Source::Subsets(elems) => {
                let mut subset: Vec<Handle> = elems
                    .iter()
                    .zip(&at)
                    .filter_map(|(&e, &taken)| (taken == 1).then_some(e))
                    .collect();
                self.heap.set_from(&mut subset)
            }
        };
        seeded.done = !seeded
            .turns
            .iter()
            .any(|&component| seeded.orders[component].advance());
        Ok(Some(member))
    }
}
