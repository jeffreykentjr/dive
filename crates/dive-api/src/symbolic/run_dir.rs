//! The counterexample files of a run (`--run-dir`), under the names Apalache
//! gives them: a TLA+ module (`violation.tla`), TLC's tool-mode output
//! (`MCviolation.out`), ITF (`violation.itf.json`) and the trace document
//! `dive validate-trace` reads (`violation.json`).
//!
//! The files are written from the validated trace of a result row, whatever
//! strategy made it. Each counterexample gets a numbered set; the names
//! without a number hold the latest one.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use dive_eval::Profile;
use dive_symbolic::{Json, Row};
use dive_trace::{Ending, TraceDoc, value_json};
use dive_value::{Ctx, Interner, Value, print};
use serde_json::{Map, Value as J, json};

use super::request::{CheckRequest, Revision};
use super::{files, validate};

/// The run directory and the counterexamples written to it.
pub(super) struct RunDir {
    dir: PathBuf,
    ctx: Ctx,
    written: Vec<J>,
}

/// The names of one counterexample's files around its number.
const FILES: [(&str, &str); 4] = [
    ("violation", ".tla"),
    ("MCviolation", ".out"),
    ("violation", ".itf.json"),
    ("violation", ".json"),
];

/// Whether writing a separate output would occupy the run directory,
/// one of its counterexample files, or a directory needed by either.
pub(super) fn conflicts(dir: &Path, output: &Path) -> bool {
    if dir.starts_with(output) {
        return true;
    }
    let Some(name) = output
        .strip_prefix(dir)
        .ok()
        .and_then(|rest| rest.iter().next())
        .and_then(|name| name.to_str())
    else {
        return false;
    };
    // The empty suffix denotes the latest result. Numbering starts at one.
    let reserved = |n: &str| !n.starts_with('0') && n.bytes().all(|digit| digit.is_ascii_digit());
    FILES.iter().any(|&(stem, suffix)| {
        name.strip_prefix(stem)
            .and_then(|rest| rest.strip_suffix(suffix))
            .is_some_and(reserved)
    })
}

impl RunDir {
    /// The run directory `dir`, which must be absent or empty, so that every
    /// file in it after the run belongs to the run.
    pub(super) fn new(dir: &Path, profile: Profile) -> Result<Self, String> {
        match std::fs::read_dir(dir) {
            Ok(mut entries) => {
                if entries.next().is_some() {
                    return Err(format!(
                        "--run-dir {} is not empty; give an absent or empty directory",
                        dir.display()
                    ));
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(format!("cannot read --run-dir {}: {error}", dir.display())),
        }
        let options = match profile {
            Profile::Tlc => dive_eval::Options::tlc(),
            Profile::Dive => dive_eval::Options::dive(),
        };
        Ok(Self {
            dir: dir.to_owned(),
            ctx: options.ctx,
            written: Vec::new(),
        })
    }

    /// Writes the files of each counterexample `row` reports and names them
    /// in it. A write that fails is named in the row and leaves the verdict as
    /// it is.
    pub(super) fn record(&mut self, request: &CheckRequest, row: &mut Row) {
        if row.get("trace_validated") != Some(&Json::from(true)) {
            return;
        }
        let mut names = Vec::new();
        if let Err(reason) = self.write_all(request, row, &mut names) {
            row.insert("run_dir_error", reason);
        }
        if !names.is_empty() {
            let names = names.into_iter().map(Json::from).collect();
            row.insert("counterexample_files", Json::Array(names));
        }
    }

    /// Writes every counterexample of `row`, adding the path of each file to
    /// `names` once.
    fn write_all(
        &mut self,
        request: &CheckRequest,
        row: &Row,
        names: &mut Vec<String>,
    ) -> Result<(), String> {
        let traces = match (
            row.get("counterexamples"),
            row.get("trace"),
            row.get("trace_file"),
        ) {
            // `--max-error`: the row's `trace` is the first of these.
            (Some(Json::Array(found)), _, _) if !found.is_empty() => found
                .iter()
                .map(validate::to_value)
                .collect::<Result<_, _>>()?,
            (_, Some(trace), _) => vec![validate::to_value(trace)?],
            (_, None, Some(Json::Str(path))) => {
                let bytes = std::fs::read(path).map_err(|error| format!("{path}: {error}"))?;
                vec![serde_json::from_slice(&bytes).map_err(|error| format!("{path}: {error}"))?]
            }
            _ => return Ok(()),
        };
        for trace in traces {
            // Several rows may report one counterexample.
            if self.written.contains(&trace) {
                continue;
            }
            for name in self.write(request, row, trace)? {
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        Ok(())
    }

    fn write(
        &mut self,
        request: &CheckRequest,
        row: &Row,
        trace: J,
    ) -> Result<Vec<String>, String> {
        let revision = row_revision(request, row)?;
        let doc = TraceDoc::from_json(&trace)?;
        let names = Interner::new();
        let states = states(&doc, &names, self.ctx)?;
        let module = Module::of(revision)?;
        std::fs::create_dir_all(&self.dir)
            .map_err(|error| format!("cannot create {}: {error}", self.dir.display()))?;
        let number = self.written.len() + 1;
        let mut written = Vec::new();
        for suffix in [number.to_string(), String::new()] {
            let contents = [
                tla(
                    &format!("violation{suffix}"),
                    &module,
                    &doc,
                    &states,
                    self.ctx,
                )?,
                tool_output(&doc, &states, self.ctx)?,
                pretty(&itf(&module.name, &doc)?)?,
                pretty(&trace)?,
            ];
            for ((stem, extension), text) in FILES.into_iter().zip(contents) {
                let path = self.dir.join(format!("{stem}{suffix}{extension}"));
                files::write_atomic(&path, text.as_bytes())
                    .map_err(|error| format!("{}: {error}", path.display()))?;
                written.push(path.to_string_lossy().into_owned());
            }
        }
        self.written.push(trace);
        Ok(written)
    }
}

/// The revision `row` is about: a check of several names it in each row.
fn row_revision<'a>(request: &'a CheckRequest, row: &Row) -> Result<&'a Revision, String> {
    let named = |index: usize, revision: &Revision| {
        row.get("module")
            == Some(&Json::from(super::strategy::symbolic::printed(
                index,
                &revision.module,
            )))
            && row.get("config")
                == Some(&Json::from(super::strategy::symbolic::printed(
                    index,
                    &revision.config,
                )))
    };
    request
        .revisions
        .iter()
        .enumerate()
        .find(|(index, revision)| named(*index, revision))
        .map(|(_, revision)| revision)
        .or_else(|| request.revisions.first())
        .ok_or_else(|| "a check without a revision".to_owned())
}

/// What the files take from the checked module.
struct Module {
    name: String,
    /// The names its context declares or defines.
    names: BTreeSet<String>,
}

impl Module {
    fn of(revision: &Revision) -> Result<Self, String> {
        let name = revision
            .module
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default();
        let analysis = dive_sema::analyze_file(&revision.module, &super::search_options(revision))
            .map_err(|error| error.to_string())?;
        let ir = dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?;
        let names = ir
            .module(ir.root())
            .context
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        Ok(Self { name, names })
    }
}

/// Each state's values in the order of the document's variables.
fn states(doc: &TraceDoc, names: &Interner, ctx: Ctx) -> Result<Vec<Vec<(String, Value)>>, String> {
    doc.states
        .iter()
        .map(|state| {
            doc.variables
                .iter()
                .map(|variable| {
                    let value = state
                        .get(variable)
                        .ok_or_else(|| format!("a state without {variable}"))?;
                    Ok((variable.clone(), value_json::from_json(value, names, ctx)?))
                })
                .collect()
        })
        .collect()
}

fn printed(value: &Value, ctx: Ctx) -> Result<String, String> {
    print::to_tlc_string(value, ctx).map_err(|error| error.to_string())
}

/// `/\ x = 1` for each variable.
fn conjuncts(state: &[(String, Value)], indent: &str, ctx: Ctx) -> Result<String, String> {
    let mut text = String::new();
    for (variable, value) in state {
        let _ = writeln!(text, "{indent}/\\ {variable} = {}", printed(value, ctx)?);
    }
    Ok(text)
}

/// The model values of a document value.
fn model_values(value: &J, found: &mut BTreeSet<String>) {
    match value {
        J::Object(members) => {
            if let Some(J::String(name)) = members.get("model") {
                found.insert(name.clone());
            }
            members
                .values()
                .for_each(|value| model_values(value, found));
        }
        J::Array(items) => items.iter().for_each(|value| model_values(value, found)),
        _ => {}
    }
}

/// What the last state shows, in a sentence.
fn ending_text(ending: Option<&Ending>) -> String {
    match ending {
        Some(Ending::Invariant(name)) => format!("Invariant {name} is violated."),
        Some(Ending::Property(name)) => format!("Action property {name} is violated."),
        Some(Ending::Deadlock) => "Deadlock reached.".to_owned(),
        Some(Ending::Lasso { .. } | Ending::Stuttering | Ending::BadPrefix(_)) => {
            "Temporal properties were violated.".to_owned()
        }
        _ => "The specification is violated.".to_owned(),
    }
}

/// The module `name`, which defines `State0` onwards over the checked
/// module's variables.
fn tla(
    name: &str,
    module: &Module,
    doc: &TraceDoc,
    states: &[Vec<(String, Value)>],
    ctx: Ctx,
) -> Result<String, String> {
    let mut body = String::new();
    for (index, state) in states.iter().enumerate() {
        let _ = write!(
            body,
            "\nState{index} ==\n{}",
            conjuncts(state, "    ", ctx)?
        );
    }
    let mut models = BTreeSet::new();
    for state in &doc.states {
        state
            .values()
            .for_each(|value| model_values(value, &mut models));
    }
    models.retain(|model| !module.names.contains(model));
    let mut text = format!("---- MODULE {name} ----\nEXTENDS {}", module.name);
    // `:>` and `@@` print the functions that are no sequence or record.
    if body.contains(" :> ") && module.name != "TLC" {
        text.push_str(", TLC");
    }
    text.push('\n');
    if !models.is_empty() {
        let declared: Vec<&str> = models.iter().map(String::as_str).collect();
        let _ = write!(text, "\nCONSTANTS {}\n", declared.join(", "));
    }
    let _ = write!(text, "\n(* {} *)\n{body}", ending_text(doc.ending.as_ref()));
    if let Some(Ending::Lasso { back_to }) = doc.ending {
        let _ = write!(
            text,
            "\n(* The last state steps back to State{back_to}. *)\n"
        );
    }
    text.push_str("\n====\n");
    Ok(text)
}

/// TLC's `-tool` output of the counterexample.
fn tool_output(
    doc: &TraceDoc,
    states: &[Vec<(String, Value)>],
    ctx: Ctx,
) -> Result<String, String> {
    let message = |code: u16, class: u8, body: &str| {
        format!("@!@!@STARTMSG {code}:{class} @!@!@\n{body}\n@!@!@ENDMSG {code} @!@!@\n")
    };
    // TLC's message numbers (`tlc2.output.EC`).
    let code = match doc.ending {
        Some(Ending::Invariant(_)) => 2110,
        Some(Ending::Property(_)) => 2112,
        Some(Ending::Deadlock) => 2114,
        _ => 2116,
    };
    let mut text = message(code, 1, &ending_text(doc.ending.as_ref()));
    text.push_str(&message(2121, 1, "The behavior up to this point is:"));
    for (index, state) in states.iter().enumerate() {
        let action = if index == 0 {
            "<Initial predicate>"
        } else {
            "<Next>"
        };
        let body = format!("{}: {action}\n{}", index + 1, conjuncts(state, "", ctx)?);
        text.push_str(&message(2217, 4, &body));
    }
    match doc.ending {
        Some(Ending::Stuttering) => {
            let body = format!("{}: Stuttering", states.len() + 1);
            text.push_str(&message(2218, 4, &body));
        }
        Some(Ending::Lasso { back_to }) => {
            let body = format!("{}: Back to state {}", states.len() + 1, back_to + 1);
            text.push_str(&message(2122, 4, &body));
        }
        _ => {}
    }
    Ok(text)
}

/// The counterexample in ITF, the trace format of Apalache (its ADR 015).
fn itf(module: &str, doc: &TraceDoc) -> Result<J, String> {
    let states = doc
        .states
        .iter()
        .enumerate()
        .map(|(index, state)| {
            let mut members = Map::new();
            members.insert("#meta".to_owned(), json!({ "index": index }));
            for variable in &doc.variables {
                let value = state
                    .get(variable)
                    .ok_or_else(|| format!("a state without {variable}"))?;
                members.insert(variable.clone(), itf_value(value)?);
            }
            Ok(J::Object(members))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut trace = json!({
        "#meta": {
            "format": "ITF",
            "source": format!("{module}.tla"),
            "description": "Created by dive",
        },
        "vars": doc.variables,
        "states": states,
    });
    if let Some(Ending::Lasso { back_to }) = doc.ending {
        trace["loop"] = json!(back_to);
    }
    Ok(trace)
}

/// A value of the trace document in ITF. ITF has no model values; Apalache
/// writes them as strings.
fn itf_value(value: &J) -> Result<J, String> {
    let all = |items: &[J]| items.iter().map(itf_value).collect::<Result<Vec<_>, _>>();
    Ok(match value {
        J::Number(number) => json!({ "#bigint": number.to_string() }),
        J::Object(members) => {
            let (tag, body) = members.iter().next().ok_or("an empty value")?;
            match (tag.as_str(), body) {
                ("int", J::String(digits)) => json!({ "#bigint": digits }),
                ("model", J::String(name)) => J::String(name.clone()),
                ("set", J::Array(items)) => json!({ "#set": all(items)? }),
                ("seq", J::Array(items)) => J::Array(all(items)?),
                ("record", J::Object(fields)) => J::Object(
                    fields
                        .iter()
                        .map(|(name, value)| Ok((name.clone(), itf_value(value)?)))
                        .collect::<Result<_, String>>()?,
                ),
                ("fcn", J::Array(pairs)) => {
                    let pairs = pairs
                        .iter()
                        .map(|pair| all(pair.as_array().ok_or("a fcn entry is a pair")?))
                        .collect::<Result<Vec<_>, _>>()?;
                    json!({ "#map": pairs })
                }
                (tag, _) => return Err(format!("unknown value `{tag}`")),
            }
        }
        other => other.clone(),
    })
}

fn pretty(value: &J) -> Result<String, String> {
    serde_json::to_string_pretty(value)
        .map(|text| text + "\n")
        .map_err(|error| error.to_string())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::itf_value;

    #[test]
    fn values_take_their_itf_forms() {
        let document = json!({"fcn": [[{"model": "a"}, {"set": [1, {"seq": [true]}]}],
            [2, {"record": {"f": {"int": "18446744073709551616"}}}]]});
        let itf = json!({"#map": [["a", {"#set": [{"#bigint": "1"}, [true]]}],
            [{"#bigint": "2"}, {"f": {"#bigint": "18446744073709551616"}}]]});
        assert_eq!(itf_value(&document), Ok(itf));
    }
}
