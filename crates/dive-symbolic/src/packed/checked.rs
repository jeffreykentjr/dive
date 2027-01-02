//! Packed checks for operators defined only on part of the layout.
//!
//! Each predicate describes source rows on which evaluation fails. State
//! predicates apply even on rows a state constraint excludes. An action
//! predicate only applies when expanding a row.

use super::lower::{self, WeightedProgram};
use super::program::{Action, Dag, Edge, Program, Property};
use super::witness::Target;
use super::word::Packed;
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
    /// How many of the program's properties TLC reads first: the failure
    /// counts only on rows where they all hold.
    pub(super) after: usize,
}

impl Failure {
    /// Whether TLC reads this far on `row`. Out of line: it is asked on few
    /// rows, and the search checks every row it generates.
    #[cold]
    #[inline(never)]
    fn read<W: Packed>(&self, properties: &[Property], row: W) -> bool {
        properties
            .iter()
            .take(self.after)
            .all(|property| property.dag.holds(property.holds, row))
    }
}

/// Refuses the first of `failures` that `row` meets, given the program's
/// `properties`.
pub(super) fn check<W: Packed>(
    failures: &[Failure],
    properties: &[Property],
    row: W,
    depth: u64,
) -> Result<(), Error> {
    for failure in failures {
        if failure.dag.holds(failure.root, row) && failure.read(properties, row) {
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
pub(super) struct Checks<W = u64> {
    pub(super) permutations: Vec<Action<W>>,
    pub(super) invariant: Vec<Failure>,
    pub(super) action: Vec<Failure>,
    /// The implied initial predicates.
    pub(super) initial: Vec<Property>,
    /// Per action property that some step breaks, that no step from a row
    /// breaks it.
    pub(super) unbroken: Vec<Property>,
    /// The steps that break an action property, with its position.
    pub(super) breaking: Vec<(usize, Action<W>)>,
    /// The steps an `ACTION_CONSTRAINT` rejects. TLC counts them and checks
    /// the invariants of their successors, and does not go on from there.
    pub(super) excluded: Vec<Action<W>>,
}

/// A packed program that checks partial operators as it searches. The
/// underlying program stays private so a search cannot omit the checks.
#[derive(Debug)]
pub struct CheckedProgram<W = u64> {
    pub(super) weighted: WeightedProgram<W>,
    pub(super) checks: Checks<W>,
}

impl<W: Packed> From<Program<W>> for CheckedProgram<W> {
    fn from(program: Program<W>) -> Self {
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
        Self::lower_within(cx, lower::CHECKED_NODE_LIMIT)
    }
}

impl<W: Packed> CheckedProgram<W> {
    /// [`CheckedProgram::lower`] for a layout that may need a wider word, with
    /// at most `nodes` decision nodes.
    ///
    /// ```
    /// # use dive_symbolic::{Error, model::Cx, packed::checked::CheckedProgram};
    /// # fn run(cx: &mut Cx<'_>) -> Result<(), Error> {
    /// use dive_symbolic::packed::lower::CHECKED_NODE_LIMIT;
    ///
    /// let program = CheckedProgram::<u128>::lower_within(cx, CHECKED_NODE_LIMIT)?;
    /// let result = program.search_within(1, 100_000, cx.limits)?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    /// As [`CheckedProgram::lower`].
    pub fn lower_within(cx: &mut Cx<'_>, nodes: usize) -> Result<Self, Error> {
        let mut checks = Checks::default();
        let weighted = lower::lower_program(cx, true, Some((&mut checks, nodes)))?;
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

    /// Keeps the states the search reaches in rows instead of the dense table,
    /// for one that does not fit in memory. Orbits numbered by rank need the
    /// table.
    ///
    /// ```
    /// # use dive_symbolic::{Error, model::Cx, packed::checked::CheckedProgram};
    /// # fn run(cx: &mut Cx<'_>) -> Result<(), Error> {
    /// let program = CheckedProgram::lower(cx)?.in_rows();
    /// let result = program.search_within(1, 100_000, cx.limits)?;
    /// # Ok(())
    /// # }
    /// ```
    #[must_use]
    pub fn in_rows(mut self) -> Self {
        let program = &mut self.weighted.program;
        if program.ranks.is_none() {
            program.membership_bits = 0;
        }
        self
    }

    pub(crate) fn program(&self) -> &Program<W> {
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
    pub fn witness(&self, depth: usize, property: usize, limits: &Limits) -> Result<Vec<W>, Error> {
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
    ) -> Result<(Vec<W>, usize), Error> {
        witness::find(&self.weighted.program, &self.checks, depth, target, limits)
    }

    /// The values of the state `row`.
    ///
    /// # Errors
    /// A refusal of a value the layout cannot decode, or a stop.
    pub fn decode(&self, cx: &mut Cx<'_>, row: W) -> Result<StateValues, Error> {
        let width = usize::try_from(cx.model.width)
            .map_err(|_| Error::Bug("a model wider than the address space".to_owned()))?;
        let mut point: Point = vec![false; width];
        for (position, bit) in (0_u32..).zip(self.bits()) {
            let slot = usize::try_from(bit.0)
                .ok()
                .and_then(|index| point.get_mut(index))
                .ok_or_else(|| Error::Bug(format!("b{} is not a state bit", bit.0)))?;
            *slot = row.has(position);
        }
        dialect::decode(cx, &point)
    }
}
