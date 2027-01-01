//! A sampled trace as the report and `--trace-dir` write it.
//!
//! Simulation already holds each trace's states as values, so the document
//! is never built as JSON: [`SimStates`] produces one state at a time for
//! writing ([`dive_trace::stream::write_document`]) and for independent
//! validation ([`crate::trace::SpecModel::validate_sample_source`]). Memory
//! for a trace is then its values, the validator's own decoded copy and the
//! written text, instead of several JSON trees of the whole trace.

use std::io::Write;

use dive_sim::Outcome;
use dive_trace::stream::{Measure, StateSource, Streamed, write_document};
use dive_trace::{Ending, Label, TraceDoc};
use serde_json::{Map, Value, json};

/// The states of a sampled trace, produced on demand in dive's JSON form.
pub(crate) struct SimStates<'a> {
    model: &'a dive_model::Model,
    trace: &'a dive_sim::Trace,
    /// What start-up evaluation drew (`dive_sim::Runtime::startup_draws`).
    startup: &'a [dive_value::Value],
    /// Variable names in document order, with their index in a state.
    names: Vec<(String, usize)>,
    /// Returns true once the run's budget is exhausted.
    stop: &'a (dyn Fn() -> bool + Sync),
}

/// What a trace claims of its end, and which of the checks that share the
/// ending's name it is about ([`TraceDoc::occurrence`]).
pub(crate) type Claim = (Ending, Option<usize>);

impl<'a> SimStates<'a> {
    pub(crate) fn new(
        model: &'a dive_model::Model,
        trace: &'a dive_sim::Trace,
        startup: &'a [dive_value::Value],
        stop: &'a (dyn Fn() -> bool + Sync),
    ) -> Self {
        let mut names: Vec<(String, usize)> = model
            .ir
            .vars()
            .iter()
            .enumerate()
            .map(|(index, &var)| (model.ir.decl(var).name.clone(), index))
            .collect();
        names.sort();
        Self {
            model,
            trace,
            startup,
            names,
            stop,
        }
    }

    /// The document around these states: its variables, `ending` and
    /// start-up draws, and for a lasso or stuttering word the properties
    /// false on it.
    ///
    /// # Errors
    /// A start-up draw with no JSON form.
    pub(crate) fn header(&self, (ending, occurrence): Claim) -> Result<TraceDoc, String> {
        let ctx = self.model.evaluator.options().ctx;
        let startup = self
            .startup
            .iter()
            .map(|value| dive_trace::value_json::to_json(value, ctx))
            .collect::<Result<Vec<_>, _>>()?;
        let mut header = TraceDoc::behavior(Vec::new())
            .unwrap_or_else(|_| unreachable!("an empty behavior is a document"))
            .with_ending(ending)
            .with_occurrence(occurrence)
            .with_startup_draws(startup)
            .with_java_time(crate::trace::recorded_java_time(self.model))
            // TLC's simulator reads a state's position as its level.
            .with_simulation();
        header.variables = self.names.iter().map(|(name, _)| name.clone()).collect();
        // The trace's number, which `TLCGet("diameter")` reads (D-057).
        // Recorded only for a model that names the key, so other documents
        // stay the same whatever the trace's position in the run.
        if names_diameter(self.model) {
            header = header.with_trace_number(self.trace.id.saturating_add(1));
        }
        // The record `TLCGet("config")` read, for the validator's `ASSUME`s,
        // and the run's trace count, which bounds a recorded trace number.
        // Recorded only when read: a trace independent of it stays the same
        // whatever the run's trace count or worker count.
        if (self.model.evaluator.config_read() || names_diameter(self.model))
            && let Some(config) = self.model.evaluator.host().and_then(|host| host.config())
            && let dive_eval::RunMode::Simulate(simulation) = config.mode
        {
            header = header.with_run(dive_trace::SimulationRun {
                simulation,
                workers: config.workers,
            });
        }
        // A lasso's loop closes on equal states, which the validator then
        // checks whatever VIEW or SYMMETRY is declared (D-037).
        if let Some((ending, properties)) = &self.trace.temporal
            && !matches!(ending, dive_sim::TemporalEnding::BadPrefix(_))
        {
            header = header
                .with_properties(properties.clone())
                .with_concrete_closure();
            // The trace claims nothing about these.
            header.unevaluated = self
                .trace
                .unevaluated
                .iter()
                .filter(|open| open.answer == dive_sim::Answer::Open)
                .map(|open| open.property.clone())
                .collect();
        }
        Ok(header)
    }

    /// The whole document of `header` and these states, held in memory.
    /// Only a lasso or stuttering word is validated this way.
    fn document(&self, header: &TraceDoc) -> Result<TraceDoc, String> {
        let mut document = header.clone();
        self.states(&mut |state| {
            document.states.push(state.values);
            document.labels.push(state.label);
            document.witnesses.push(state.witnesses);
            document.draws.push(state.draws);
            Ok(())
        })?;
        if document.witnesses.iter().all(Vec::is_empty) {
            document.witnesses.clear();
        }
        if document.draws.iter().all(Vec::is_empty) {
            document.draws.clear();
        }
        Ok(document)
    }

    /// The run ended on an evaluation error in the step out of the last state.
    fn step_error(&self) -> bool {
        self.trace.step_error
    }

    /// True for a lasso or stuttering word.
    fn periodic(&self) -> bool {
        matches!(
            &self.trace.temporal,
            Some((
                dive_sim::TemporalEnding::Lasso { .. } | dive_sim::TemporalEnding::Stuttering,
                _
            ))
        )
    }

    fn label(&self, state: usize) -> Option<Label> {
        let (name, location) = self.action(state);
        name.map(|name| Label { name, location })
    }

    /// The name, if it has one, and the source location of the action of
    /// the step into state `state`.
    pub(crate) fn action(&self, state: usize) -> (Option<String>, Option<String>) {
        let action = state
            .checked_sub(1)
            .and_then(|step| self.trace.actions.get(step))
            .and_then(|&index| self.model.actions.get(index));
        action.map_or((None, None), |action| {
            (
                crate::core_engine::action_name(self.model, action),
                Some(action.label().to_owned()),
            )
        })
    }

    /// Returns true once the run's budget is exhausted.
    pub(crate) fn stop(&self) -> &(dyn Fn() -> bool + Sync) {
        self.stop
    }

    /// State `index`'s values in dive's JSON form.
    pub(crate) fn values(&self, index: usize) -> Result<Map<String, Value>, String> {
        let ctx = self.model.evaluator.options().ctx;
        let state = self
            .trace
            .states
            .get(index)
            .ok_or_else(|| "a state past the trace".to_owned())?;
        let mut values = Map::new();
        for (name, at) in &self.names {
            let value = state
                .get(*at)
                .and_then(Option::as_ref)
                .ok_or_else(|| "incomplete sampled trace".to_owned())?;
            values.insert(name.clone(), dive_trace::value_json::to_json(value, ctx)?);
        }
        Ok(values)
    }
}

impl StateSource for SimStates<'_> {
    fn len(&self) -> usize {
        self.trace.states.len()
    }

    fn states(&self, each: &mut dyn FnMut(Streamed) -> Result<(), String>) -> Result<(), String> {
        let ctx = self.model.evaluator.options().ctx;
        let mut drawn = self.trace.witnesses.iter().peekable();
        let mut random = self.trace.draws.iter().peekable();
        for index in 0..self.trace.states.len() {
            if (self.stop)() {
                return Err("run budget exhausted during trace serialization".to_owned());
            }
            let witnesses = values_at(&mut drawn, index, ctx)?;
            let recorded = values_at(&mut random, index, ctx)?;
            each(Streamed {
                values: self.values(index)?,
                label: self.label(index),
                witnesses,
                draws: recorded,
            })?;
        }
        Ok(())
    }
}

/// The values `list` (state index, values; by increasing index) records
/// for state `index`, in dive's JSON form, consuming the entries up to it.
fn values_at(
    list: &mut std::iter::Peekable<std::slice::Iter<'_, (usize, Vec<dive_value::Value>)>>,
    index: usize,
    ctx: dive_value::Ctx,
) -> Result<Vec<Value>, String> {
    let mut out = Vec::new();
    while let Some((state, members)) = list.next_if(|(state, _)| *state <= index) {
        if *state == index {
            for member in members {
                out.push(dive_trace::value_json::to_json(member, ctx)?);
            }
        }
    }
    Ok(out)
}

/// How `trace`, number `number` of the report, ends under the run's
/// `outcome`: a trace that decided nothing is a `terminal` word when it
/// stopped at a state with no admitted successor, else a `behavior`.
pub(crate) fn ending(outcome: &Outcome, number: usize, trace: &dive_sim::Trace) -> Claim {
    match outcome {
        _ if trace.temporal.is_some() => deciding_ending(outcome, trace),
        Outcome::Violation {
            trace: deciding, ..
        } if *deciding == number => deciding_ending(outcome, trace),
        _ if trace.terminal => (Ending::Terminal, None),
        _ => (Ending::Behavior, None),
    }
}

/// How `trace`, which decided `outcome`, ends: its temporal word, its
/// violation, or a behavior.
pub(crate) fn deciding_ending(outcome: &Outcome, trace: &dive_sim::Trace) -> Claim {
    if let Some((ending, _)) = &trace.temporal {
        let ending = match ending {
            dive_sim::TemporalEnding::Lasso { back_to } => Ending::Lasso { back_to: *back_to },
            dive_sim::TemporalEnding::Stuttering => Ending::Stuttering,
            dive_sim::TemporalEnding::BadPrefix(name) => Ending::BadPrefix(name.clone()),
        };
        return (ending, None);
    }
    match outcome {
        Outcome::Violation {
            kind,
            name,
            occurrence,
            ..
        } => match *kind {
            "invariant" => (
                Ending::Invariant(name.clone().unwrap_or_default()),
                *occurrence,
            ),
            "property" => (
                Ending::Property(name.clone().unwrap_or_default()),
                *occurrence,
            ),
            _ => (Ending::Deadlock, None),
        },
        _ => (Ending::Behavior, None),
    }
}

/// Independently validates `source`'s trace, whose document is `header`:
/// a sample or a finite violation (`sample`) as simulation found it, a prefix
/// whose next step has an evaluation error with that error, a word that claims
/// an error in its last state with that claim, or another
/// diagnostic error prefix as an ordinary finite word. A lasso or stuttering
/// word is checked whole on a fresh session: every step including the
/// closing one, fairness, and the complete false-property set.
///
/// # Errors
/// An interrupted validation; the inner error is why the word could not be
/// built.
pub(crate) fn validate(
    model: &crate::trace::SpecModel,
    header: &TraceDoc,
    source: &SimStates<'_>,
    sample: bool,
    control: std::sync::Arc<dyn dive_eval::HostControl>,
) -> Result<Result<dive_trace::Report, String>, dive_trace::ValidationRunError> {
    #[cfg(test)]
    if let Some(report) = tests::planted(model) {
        return report.map(Ok);
    }
    if source.periodic() {
        return Ok(source
            .document(header)
            .map(|document| model.validate(&document)));
    }
    if matches!(
        header.ending,
        Some(Ending::InvariantError { .. } | Ending::EvaluationError { .. })
    ) {
        return match source.document(header) {
            Ok(document) => model.validate_error_claim(&document, control).map(Ok),
            Err(feature) => Ok(Err(feature)),
        };
    }
    if source.step_error() {
        model
            .validate_sample_error_source(header, source, control)
            .map(Ok)
    } else if sample {
        model
            .validate_sample_source(header, source, control)
            .map(Ok)
    } else {
        // Diagnostic error prefixes can include the actual failing row.
        // They carry no claim that every safety obligation passed there.
        model.validate_source(header, source, control).map(Ok)
    }
}

/// The indices of the states that differ from the state before them (the
/// first always), as TLC prints a trace.
pub(crate) fn distinct_states(
    model: &dive_model::Model,
    trace: &dive_sim::Trace,
    stop: &dyn Fn() -> bool,
) -> Result<Vec<usize>, String> {
    let mut kept = Vec::<usize>::new();
    for (index, state) in trace.states.iter().enumerate() {
        if stop() {
            return Err("run budget exhausted during trace compression".to_owned());
        }
        let same = if let Some(&previous) = kept.last() {
            let mut equal = true;
            for (left, right) in trace.states[previous].iter().zip(state.iter()) {
                if let (Some(left), Some(right)) = (left, right) {
                    equal &= model
                        .evaluator
                        .equal_values(left, right)
                        .map_err(|error| format!("simulation trace compression: {error}"))?;
                }
            }
            equal
        } else {
            false
        };
        if !same {
            kept.push(index);
        }
    }
    Ok(kept)
}

/// A report entry being written to `W`: its text up to the document, then
/// the document, then the rest once the trace is validated.
pub(crate) struct Entry<W: Write> {
    out: W,
    id: u64,
    length: usize,
    ending: Value,
    document_sha256: String,
}

/// One kept trace's report entry and the summary that replaces it when the
/// report byte bound leaves no room for it.
#[derive(Debug)]
pub(crate) struct Written {
    pub(crate) text: String,
    pub(crate) summary: String,
}

/// Writes both to `out` and to a [`Measure`].
struct Tee<'a, W: Write> {
    out: &'a mut W,
    measure: &'a mut Measure,
}

impl<W: Write> Write for Tee<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.out.write_all(bytes)?;
        self.measure.write_all(bytes)?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.out.flush()
    }
}

impl<W: Write> Entry<W> {
    /// Starts the entry of `source`'s trace on `out`: the `ALIAS`
    /// rendering's JSON text, if the model has one (`null` when it could not
    /// be rendered), then the document, written state by state.
    ///
    /// # Errors
    /// Why a state cannot be written (a value with no JSON form, the
    /// budget, or the writer).
    pub(crate) fn begin(
        mut out: W,
        header: &TraceDoc,
        source: &SimStates<'_>,
        alias: Option<&str>,
    ) -> Result<Self, String> {
        let io = |error: std::io::Error| error.to_string();
        out.write_all(b"{").map_err(io)?;
        if let Some(alias) = alias {
            out.write_all(b"\"alias\":").map_err(io)?;
            out.write_all(alias.as_bytes()).map_err(io)?;
            out.write_all(b",").map_err(io)?;
        }
        out.write_all(b"\"document\":").map_err(io)?;
        let mut measure = Measure::default();
        write_document(
            header,
            source,
            &mut Tee {
                out: &mut out,
                measure: &mut measure,
            },
        )
        .map_err(io)?;
        Ok(Self {
            out,
            id: source.trace.id,
            length: source.len(),
            ending: header.ending.as_ref().map_or(Value::Null, Ending::to_json),
            document_sha256: measure.sha256_hex(),
        })
    }

    /// Completes the entry with the states TLC would print (`tlc`) and the
    /// trace's validation, and returns the writer and the entry's summary.
    ///
    /// # Errors
    /// Why a state cannot be written.
    pub(crate) fn finish(
        mut self,
        source: &SimStates<'_>,
        tlc: &[usize],
        validation: &Value,
    ) -> Result<(W, String), String> {
        let io = |error: std::io::Error| error.to_string();
        let id = self.id;
        write!(self.out, ",\"id\":{id},\"tlc_states\":[").map_err(io)?;
        for (n, &index) in tlc.iter().enumerate() {
            if n > 0 {
                self.out.write_all(b",").map_err(io)?;
            }
            let values = Value::Object(source.values(index)?);
            serde_json::to_writer(&mut self.out, &values).map_err(|error| error.to_string())?;
        }
        self.out.write_all(b"],\"validation\":").map_err(io)?;
        serde_json::to_writer(&mut self.out, validation).map_err(|error| error.to_string())?;
        self.out.write_all(b"}").map_err(io)?;
        let summary = json!({
            "id": id,
            "summary": {
                "reason": "report byte bound",
                "length": self.length,
                "ending": self.ending,
                "document_sha256": self.document_sha256,
            },
            "validation": validation,
        })
        .to_string();
        Ok((self.out, summary))
    }
}

impl Entry<Vec<u8>> {
    /// [`Self::finish`] of an entry written to memory, as the report keeps it.
    pub(crate) fn finish_text(
        self,
        source: &SimStates<'_>,
        tlc: &[usize],
        validation: &Value,
    ) -> Result<Written, String> {
        let (text, summary) = self.finish(source, tlc, validation)?;
        let text = String::from_utf8(text).map_err(|error| error.to_string())?;
        Ok(Written { text, summary })
    }
}

/// Whether the model contains the string `"diameter"`, which a
/// `TLCGet("diameter")` needs (its key is a literal).
fn names_diameter(model: &dive_model::Model) -> bool {
    model
        .ir
        .nodes()
        .iter()
        .any(|node| matches!(&node.expr, dive_ir::Expr::Str(key) if key.as_ref() == "diameter"))
}

#[cfg(test)]
mod tests {
    #![allow(clippy::expect_used, reason = "test fixtures")]

    use dive_trace::{Fault, Report, Validation, ValidationProgress, ValidationRunError};

    const BUG: &str = "a planted bug";

    /// The replay of a trace of `ForgedBug` reports a bug in dive, and that of
    /// `ForgedStop` ends in one.
    pub(super) fn planted(
        model: &crate::trace::SpecModel,
    ) -> Option<Result<Report, ValidationRunError>> {
        let ir = &model.model().ir;
        match ir.module(ir.root()).name.as_str() {
            "ForgedBug" => Some(Ok(Report {
                validation: Validation::Unsupported(BUG.to_owned()),
                notes: Vec::new(),
                length: 1,
                fault: Some(Fault::Bug(BUG.to_owned())),
            })),
            "ForgedStop" => Some(Err(ValidationRunError::EvaluationFailure {
                error: dive_eval::EvalError::bug(BUG),
                progress: ValidationProgress {
                    checks_passed: 0,
                    state: None,
                    check: None,
                },
            })),
            _ => None,
        }
    }

    /// `dive simulate` ends in 4 when the replay of a trace meets a bug in
    /// dive, whatever the run found and wherever it writes the trace (#2566).
    #[test]
    fn a_bug_in_the_replay_of_a_simulated_trace_is_an_internal_error() {
        for (name, planted) in [("Honest", false), ("ForgedBug", true), ("ForgedStop", true)] {
            for (invariant, exit) in [("x < 9", 0), ("x < 2", 10), ("x < 2 \\/ 1 \\div 0 = 1", 13)]
            {
                for files in [false, true] {
                    let folder = std::env::temp_dir().join(format!(
                        "dive-simulated-{name}-{exit}-{files}-{}",
                        std::process::id()
                    ));
                    let _ = std::fs::remove_dir_all(&folder);
                    std::fs::create_dir_all(&folder).expect("directory");
                    let file = folder.join(format!("{name}.tla"));
                    std::fs::write(
                        &file,
                        format!(
                            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nInv == {invariant}\n====\n"
                        ),
                    )
                    .expect("module");
                    std::fs::write(
                        file.with_extension("cfg"),
                        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                    )
                    .expect("configuration");
                    let request = crate::simulate::SimulateRequest {
                        file,
                        seed: Some(0),
                        traces: 2,
                        depth: Some(5),
                        trace_dir: files.then(|| folder.join("traces")),
                        ..crate::simulate::SimulateRequest::default()
                    };
                    let report = crate::simulate::simulate_file(&request).expect("report");
                    let document = report.to_json();
                    let _ = std::fs::remove_dir_all(&folder);
                    let at = format!("{name} {invariant} {files}: {document}");
                    if planted {
                        assert_eq!(document["exit_code"], 4, "{at}");
                        assert_eq!(document["result"], "internal-error", "{at}");
                        let message = document["message"].as_str().expect("message");
                        assert!(message.contains(BUG), "{at}");
                    } else {
                        assert_eq!(document["exit_code"], exit, "{at}");
                    }
                }
            }
        }
    }
}
