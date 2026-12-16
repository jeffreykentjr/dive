//! The exhaustive representation chosen by `auto`, following `scripts/symbolic/auto.py`.

use std::sync::Arc;

use crate::bdd::Manager;
use crate::bind;
use crate::dialect::Base;
use crate::error::Error;
use crate::input::SymbolicInput;
use crate::limits::Limits;
use crate::model::{Bound, Cx};
use crate::occupancy::source::{self, Source};
use crate::packed::{lower, program::Program};
use crate::probe::Silent;
use crate::whole;

/// The representation `auto` chose.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Selection {
    /// The occupancy strategy, with this layout invariant.
    Occupancy {
        /// The invariant.
        invariant: String,
    },
    /// The compiled strategy, with this layout invariant.
    Compiled {
        /// The invariant.
        invariant: String,
    },
    /// The symbolic engine, with this layout invariant.
    Symbolic {
        /// The invariant.
        invariant: String,
    },
    /// The whole-values model, with this layout invariant.
    WholeValues {
        /// The invariant.
        invariant: String,
    },
    /// No finite representation admits the request.
    Core {
        /// Why.
        reason: String,
    },
}

/// An admitted bit-level search. Its handles belong to its manager.
pub struct Bits {
    /// Manager used for binding and for the subsequent search.
    pub manager: Manager,
    /// The bound source or value-permutation model.
    pub bound: Bound,
    /// The packed program when lowering admitted the bound source.
    pub program: Option<Program>,
}

/// An admitted representation, ready to search without binding again.
#[non_exhaustive]
pub enum Admitted {
    /// A population model.
    Occupancy {
        /// The layout invariant.
        invariant: String,
        /// The admitted model.
        model: Source,
    },
    /// A packed, ordinary symbolic or value-permutation model.
    Bits {
        /// The layout invariant.
        invariant: String,
        /// The bound search.
        model: Box<Bits>,
    },
    /// A whole-values model.
    WholeValues {
        /// The layout invariant.
        invariant: String,
        /// The admitted model.
        model: whole::Model,
    },
    /// Every configured layout was declined.
    Core,
}

/// Why automatic selection asks Core to run the unmodified request.
pub const NO_LAYOUT: &str = "no configured invariant admits a complete finite layout";

impl Admitted {
    /// The public description of the selected representation.
    #[must_use]
    pub fn selection(&self) -> Selection {
        match self {
            Self::Occupancy { invariant, .. } => Selection::Occupancy {
                invariant: invariant.clone(),
            },
            Self::Bits { invariant, model } if model.program.is_some() => Selection::Compiled {
                invariant: invariant.clone(),
            },
            Self::Bits { invariant, .. } => Selection::Symbolic {
                invariant: invariant.clone(),
            },
            Self::WholeValues { invariant, .. } => Selection::WholeValues {
                invariant: invariant.clone(),
            },
            Self::Core => Selection::Core {
                reason: NO_LAYOUT.to_owned(),
            },
        }
    }
}

/// Chooses a representation for `input` with no additional packed memory cap.
/// # Errors
/// A resource stop or an unexpected failure during admission.
pub fn select(input: &SymbolicInput, limits: &Limits) -> Result<Selection, Error> {
    let admitted = admit(input, limits, None)?;
    limits.check()?;
    Ok(admitted.selection())
}

/// Admits the first population model, or the first finite layout, in
/// configuration order. Packing uses the direct 22–32 bit window and at
/// most a quarter of the optional memory budget in bytes for dense membership.
/// # Errors
/// A resource stop or an unexpected failure during admission.
pub fn admit(
    input: &SymbolicInput,
    limits: &Limits,
    max_memory: Option<u64>,
) -> Result<Admitted, Error> {
    limits.check()?;
    for invariant in &input.invariants {
        limits.check()?;
        match source::admit(input, &invariant.name) {
            Ok(model) if model.owners().len() <= 8192 => {
                return Ok(Admitted::Occupancy {
                    invariant: invariant.name.clone(),
                    model,
                });
            }
            Err(error) if !error.is_unsupported() => return Err(error),
            _ => {}
        }
    }

    let mut manager = Manager::new(limits)?;
    for invariant in &input.invariants {
        limits.check()?;
        let request = bind::Request {
            input,
            type_invariant: Some(&invariant.name),
            order_by_path: false,
            single_partition: false,
            learned: None,
            direct_induction: false,
            defer_escapes: false,
        };
        match bind::step(&mut manager, &request, limits, &mut Silent) {
            Ok(mut bound) => {
                let program = packed(&mut manager, &mut bound, limits, max_memory)?;
                return Ok(Admitted::Bits {
                    invariant: invariant.name.clone(),
                    model: Box::new(Bits {
                        manager,
                        bound,
                        program,
                    }),
                });
            }
            Err(error) if error.is_unsupported() => {}
            Err(error) => return Err(error),
        }
        if !whole::whole_record_layout(input, invariant.expr)? {
            continue;
        }
        match whole::bind(input, invariant.expr, limits, &mut Silent) {
            Ok(model) => {
                return Ok(Admitted::WholeValues {
                    invariant: invariant.name.clone(),
                    model,
                });
            }
            Err(error) if error.is_unsupported() => {}
            Err(error) => return Err(error),
        }
    }
    Ok(Admitted::Core)
}

fn packed(
    manager: &mut Manager,
    bound: &mut Bound,
    limits: &Limits,
    max_memory: Option<u64>,
) -> Result<Option<Program>, Error> {
    let width = bound.model.width;
    if !bound.dialect.as_any().is::<Base>()
        || !bound.model.no_partials(manager)
        || !(22..=32).contains(&width)
        || max_memory.is_some_and(|bytes| (1_u64 << width) > bytes.saturating_mul(2))
        || !bound
            .model
            .effects
            .keys()
            .any(|(_, effect)| effect.len() > 1)
    {
        return Ok(None);
    }
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut probe = Silent;
    let mut cx = Cx::new(
        &ir,
        manager,
        &mut bound.model,
        &*bound.dialect,
        limits,
        &mut probe,
    );
    match lower::lower(&mut cx) {
        Ok(program) => Ok(Some(program)),
        Err(error) if error.is_unsupported() => Ok(None),
        Err(error) => Err(error),
    }
}
