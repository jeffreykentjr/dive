//! Evaluate only pure state expressions on a completely validated word.

use dive_ir::{DefKind, Effects, Level};
use serde_json::Value;

use super::{Report, SpecModel, Trace, TraceDoc, Validation, ValidationRunError, on_big_stack};

impl SpecModel {
    /// Validate the trace, then evaluate the named zero-argument definitions
    /// in each recorded state. Each row maps names to trace-format JSON values.
    /// A failed validation or evaluation returns no rows. In particular, a
    /// missing or unsupported expression makes the request unsupported.
    ///
    /// ```
    /// # fn inspect(model: &dive_api::trace::SpecModel, doc: &dive_api::trace::TraceDoc)
    /// # -> Result<(), dive_api::trace::ValidationRunError> {
    /// let (report, rows) = model.try_evaluate(doc, &["Bound"])?;
    /// if report.validation.is_valid() {
    ///     assert_eq!(rows.len(), report.length);
    /// }
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    /// As [`Self::try_read`], including evaluation thread failure.
    pub fn try_evaluate(
        &self,
        doc: &TraceDoc,
        names: &[&str],
    ) -> Result<(Report, Vec<Value>), ValidationRunError> {
        self.evaluate_from(doc, names, 0)
    }

    /// A postcondition may be undefined before the tested step.
    pub(crate) fn evaluate_from(
        &self,
        doc: &TraceDoc,
        names: &[&str],
        start: usize,
    ) -> Result<(Report, Vec<Value>), ValidationRunError> {
        let (mut report, trace) = self.try_read(doc)?;
        if !report.validation.is_valid() {
            return Ok((report, Vec::new()));
        }
        let rows = on_big_stack(|| {
            let trace = trace
                .as_ref()
                .filter(|t| t.states.len() == report.length)
                .ok_or("expression evaluation needs all recorded states")?;
            self.evaluate_states(trace, names, start)
        })
        .map_err(|error| ValidationRunError::ThreadFailure(error.to_string()))?;
        match rows {
            Ok(values) => Ok((report, values)),
            Err(reason) => {
                report.validation = Validation::Unsupported(reason);
                Ok((report, Vec::new()))
            }
        }
    }

    fn evaluate_states(
        &self,
        trace: &Trace,
        names: &[&str],
        start: usize,
    ) -> Result<Vec<Value>, String> {
        let model = self.model();
        let ev = &model.evaluator;
        let mut requested = Vec::new();
        for &name in names {
            let id = model
                .ir
                .root_def(name)
                .ok_or_else(|| format!("unknown trace expression `{name}`"))?;
            let id = ev.redirected(id);
            let def = model.ir.def(id);
            if !def.params.is_empty() || !matches!(def.kind, DefKind::Operator | DefKind::Function)
            {
                return Err(format!(
                    "trace expression `{name}` must be a zero-argument definition"
                ));
            }
            let assigned = ev.value_override(id);
            if assigned.is_none()
                && (def.std.is_some()
                    || !matches!(def.level, Level::Constant | Level::State)
                    || def.effects.intersects(
                        Effects::IMPURE
                            .union(Effects::LIVE_TLCGET)
                            .union(Effects::TEMPORAL),
                    )
                    || ev.impure_on_trace(id))
            {
                return Err(format!(
                    "trace expression `{name}` must be a pure constant or state expression"
                ));
            }
            requested.push((name, id, assigned));
        }
        let mut rows = Vec::with_capacity(trace.states.len());
        for (index, values) in trace.states.iter().enumerate().skip(start) {
            if values.iter().any(Option::is_none) {
                return Err(format!(
                    "trace expression evaluation needs a complete state {}",
                    index + 1
                ));
            }
            let state = dive_eval::St::state(values.clone());
            let mut row = serde_json::Map::new();
            for (name, id, assigned) in &requested {
                let result = assigned
                    .clone()
                    .map_or_else(|| ev.eval_def(*id, &state), Ok)
                    .map_err(|e| e.to_string())
                    .and_then(|v| dive_trace::value_json::to_json(&v, ev.options().ctx))
                    .map_err(|e| {
                        format!("trace expression `{name}` at state {}: {e}", index + 1)
                    })?;
                row.insert((*name).to_owned(), result);
            }
            rows.push(Value::Object(row));
        }
        Ok(rows)
    }
}
