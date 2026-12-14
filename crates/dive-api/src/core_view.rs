//! Core's complete behavior graph as a `VIEW` quotient to certify
//! ([`dive_liveness::view`]).

use dive_liveness::view::{Original, Quotient};
use dive_runtime::budget::{EvaluationControl, Phase};
use dive_runtime::capture::CsrCapture;
use dive_runtime::{CheckOptions, Verdict};
use dive_value::Value;

use crate::core_native_graph::NativeGraph;
use crate::core_native_values::NativeValues;

/// The classes of Core's captured graph, read through its native values.
struct NativeQuotient<'g, 'm> {
    graph: &'g NativeGraph,
    values: &'g mut NativeValues<'m>,
    csr: CsrCapture<'g>,
    control: &'g EvaluationControl,
}

impl NativeQuotient<'_, '_> {
    fn read(&mut self, row: usize) -> Result<Vec<Value>, String> {
        let vals = self
            .values
            .read_retained(self.graph, row, self.control)
            .map_err(|e| format!("{e:?}"))?;
        vals.iter()
            .cloned()
            .collect::<Option<Vec<Value>>>()
            .ok_or_else(|| "a state with an unassigned variable".to_owned())
    }
}

impl Quotient for NativeQuotient<'_, '_> {
    fn vertices(&self) -> usize {
        self.csr.state_count()
    }

    fn roots(&self) -> Vec<usize> {
        self.csr.roots().to_vec()
    }

    fn representative(&mut self, vertex: usize) -> Result<Vec<Value>, String> {
        let row = self
            .csr
            .representative_row(vertex)
            .ok_or_else(|| format!("class {vertex} has no representative"))?;
        self.read(row)
    }

    fn successors(&mut self, vertex: usize) -> Result<Vec<Original>, String> {
        let malformed = || format!("class {vertex} has a malformed row");
        let range = self.csr.outgoing_range(vertex).ok_or_else(malformed)?;
        let count = self.csr.original_count(vertex).ok_or_else(malformed)?;
        let mut out = Vec::with_capacity(count);
        for position in 0..count {
            let row = self
                .csr
                .original_row(vertex, position)
                .ok_or_else(malformed)?;
            let target = self
                .csr
                .target(range.start + position)
                .ok_or_else(malformed)?;
            let action = self
                .csr
                .original_action(vertex, position)
                .map(|a| a as usize);
            out.push(Original {
                action,
                state: self.read(row)?,
                target,
            });
        }
        Ok(out)
    }
}

/// Why temporal checking on Core's complete `VIEW` quotient is not exact,
/// or `Ok` when every class is certified. A stop is the run budget's.
pub(crate) fn certify<'a>(
    model: &dive_model::Model,
    atoms: impl IntoIterator<Item = &'a dive_liveness::plan::PredicateAtom>,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    options: &CheckOptions,
    control: &std::sync::Arc<EvaluationControl>,
) -> Result<(), Result<String, Verdict>> {
    let csr = CsrCapture::checked_targets(graph.input(), graph.limits(), control).map_err(Err)?;
    let mut quotient = NativeQuotient {
        graph,
        values,
        csr,
        control,
    };
    let budget = &options.budget;
    let mut stopped = None;
    let mut stop = || match budget.poll() {
        Ok(None) => false,
        Ok(Some(exhausted)) => {
            stopped = Some(Verdict::Stopped(Box::new(
                exhausted.during(Phase::Temporal),
            )));
            true
        }
        Err(error) => {
            stopped = Some(Verdict::BudgetMeasurement { error });
            true
        }
    };
    // The run's control reaches the hidden evaluations, so a time limit or
    // cancellation stops them too.
    let certified = match control.enter(&model.evaluator) {
        Ok(_scope) => dive_liveness::view::certify(model, atoms, &mut quotient, &mut stop),
        Err(error) => {
            return Err(Err(Verdict::InternalError {
                message: format!("could not control the VIEW certificate: {error}"),
            }));
        }
    };
    match certified {
        Ok(()) => Ok(()),
        Err(dive_liveness::view::Uncertified::Stopped) => {
            // An interrupted hidden evaluation stops before `stop` has read
            // the budget; reading it again keeps an earlier verdict.
            stop();
            Err(Err(stopped.unwrap_or_else(|| Verdict::InternalError {
                message: "VIEW certificate stopped without a budget stop".into(),
            })))
        }
        Err(reason) => Err(Ok(reason.to_string())),
    }
}
