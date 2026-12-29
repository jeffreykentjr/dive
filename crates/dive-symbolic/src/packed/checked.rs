//! Packed checks for operators defined only on part of the layout.
//!
//! Each predicate describes source rows on which evaluation fails. State
//! predicates apply even on rows a state constraint excludes. An action
//! predicate only applies when expanding a row.

use super::lower::{self, WeightedProgram};
use super::program::{Action, Dag, Edge, Program, Property};
use super::witness::Target;
use super::{search, witness};
use crate::bdd::Bit;
use crate::dialect;
use crate::error::Error;
use crate::limits::Limits;
use crate::model::{Cx, Point};
use crate::witness::StateValues;

#[derive(Debug)]
pub(super) struct Failure {
    pub(super) reason: String,
    pub(super) dag: Dag,
    pub(super) root: Edge,
}

pub(super) fn check(failures: &[Failure], row: u64, depth: u64) -> Result<(), Error> {
    for failure in failures {
        if failure.dag.holds(failure.root, row) {
            let error = Error::refusal(format!(
                "compiled search with a partial operator that can fail: {}",
                failure.reason
            ));
            return Err(match usize::try_from(depth) {
                Ok(layer) => error.at_layer(layer),
                Err(_) => error,
            });
        }
    }
    Ok(())
}

#[derive(Debug, Default)]
pub(super) struct Checks {
    pub(super) permutations: Vec<Action>,
    pub(super) invariant: Vec<Failure>,
    pub(super) action: Vec<Failure>,
    /// The implied initial predicates.
    pub(super) initial: Vec<Property>,
    /// Per action property that some step breaks, that no step from a row
    /// breaks it.
    pub(super) unbroken: Vec<Property>,
    /// The steps that break an action property, with its position.
    pub(super) breaking: Vec<(usize, Action)>,
    /// The steps an `ACTION_CONSTRAINT` rejects. TLC counts them and checks
    /// the invariants of their successors, and does not go on from there.
    pub(super) excluded: Vec<Action>,
}

/// A packed program that checks partial operators as it searches. The
/// underlying program stays private so a search cannot omit the checks.
#[derive(Debug)]
pub struct CheckedProgram {
    pub(super) weighted: WeightedProgram,
    pub(super) checks: Checks,
}

impl From<Program> for CheckedProgram {
    fn from(program: Program) -> Self {
        Self {
            weighted: program.into(),
            checks: Checks::default(),
        }
    }
}

impl CheckedProgram {
    /// Lowers a bound model with the multiplicities of [`lower::lower_weighted`]
    /// and the predicates for partial operators.
    ///
    /// # Errors
    /// As [`lower::lower_weighted`], also accepting a layout with declared
    /// variables but no state bits when there is no symmetry. Only the
    /// empty bit vector can be admitted and each guard is constant.
    /// The decision node limit includes the extra predicates.
    ///
    /// ```
    /// # use dive_symbolic::{Error, model::Cx, packed::checked::CheckedProgram};
    /// # fn run(cx: &mut Cx<'_>) -> Result<(), Error> {
    /// let program = CheckedProgram::lower(cx)?;
    /// let result = program.search_within(1, 100_000, cx.limits)?;
    /// # Ok(())
    /// # }
    /// ```
    pub fn lower(cx: &mut Cx<'_>) -> Result<Self, Error> {
        let mut checks = Checks::default();
        let weighted = lower::lower_program(cx, true, Some(&mut checks))?;
        Ok(Self { weighted, checks })
    }

    /// The state bits from least to most significant packed position.
    #[must_use]
    pub fn bits(&self) -> &[Bit] {
        &self.weighted.program.bits
    }

    /// The dense membership capacity in bits, or zero for a sparse search.
    #[must_use]
    pub fn membership_bits(&self) -> u64 {
        self.weighted.program.membership_bits
    }

    /// The space reserved for the dense membership table in bytes.
    #[must_use]
    pub fn bitset_bytes(&self) -> u64 {
        search::bitset_bytes(&self.weighted.program)
    }

    pub(crate) fn program(&self) -> &Program {
        &self.weighted.program
    }

    /// The generated successors the action at `position` stands for.
    pub(crate) fn weight(&self, position: usize) -> u64 {
        self.weighted.weights.get(position).copied().unwrap_or(1)
    }

    /// Whether a row can stand for other states of its orbit.
    pub(crate) fn reduced(&self) -> bool {
        self.program().roles > 1 || !self.checks.permutations.is_empty()
    }

    /// Reconstructs a finding of [`Self::search_within`]. The search
    /// already checked the rows through the reported layer.
    ///
    /// # Errors
    /// As [`witness::witness`].
    pub fn witness(
        &self,
        depth: usize,
        property: usize,
        limits: &Limits,
    ) -> Result<Vec<u64>, Error> {
        witness::with_checks(
            &self.weighted.program,
            &self.checks,
            depth,
            property,
            limits,
        )
    }

    /// The first path of `depth` rows that ends in a finding of the kind
    /// `target`, with the position of the property it breaks, 0 for a
    /// deadlock.
    ///
    /// # Errors
    /// As [`witness::witness`].
    pub fn finding(
        &self,
        depth: usize,
        target: Target,
        limits: &Limits,
    ) -> Result<(Vec<u64>, usize), Error> {
        witness::find(&self.weighted.program, &self.checks, depth, target, limits)
    }

    /// The values of the state `row`.
    ///
    /// # Errors
    /// A refusal of a value the layout cannot decode, or a stop.
    pub fn decode(&self, cx: &mut Cx<'_>, row: u64) -> Result<StateValues, Error> {
        let width = usize::try_from(cx.model.width)
            .map_err(|_| Error::Bug("a model wider than the address space".to_owned()))?;
        let mut point: Point = vec![false; width];
        for (position, bit) in self.bits().iter().enumerate() {
            let slot = usize::try_from(bit.0)
                .ok()
                .and_then(|index| point.get_mut(index))
                .ok_or_else(|| Error::Bug(format!("b{} is not a state bit", bit.0)))?;
            *slot = (row >> position) & 1 == 1;
        }
        dialect::decode(cx, &point)
    }
}
