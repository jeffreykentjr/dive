//! Runs one entry of `conformance/symbolic-behavior/` through the symbolic
//! checker and prints what a user would see: every result row as a line of
//! JSON, then `{"exit": N}`, the command line's exit status.
//!
//! ```text
//! symbolic_behavior [--image-threads N] [--initial-predicate-above N] REQUEST.json
//! ```
//!
//! `dive-conformance behavior` writes the request beside the entry's source
//! files and compares the rows with the committed records. A test seam, not
//! a shipped tool: it reaches engine switches `dive check` does not take.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Mode, NamedInduction, ObligationRequest, Outcome, PathReceipt,
    ProofKey, Revision, Row, Strategy,
};
use serde_json::Value;

fn text(value: &Value, key: &str) -> Option<String> {
    value.get(key).and_then(Value::as_str).map(str::to_owned)
}

fn flag(value: &Value, key: &str) -> bool {
    value.get(key).and_then(Value::as_bool).unwrap_or(false)
}

fn number(value: &Value) -> Result<u32, String> {
    value
        .as_u64()
        .and_then(|value| u32::try_from(value).ok())
        .ok_or_else(|| format!("not a bound: {value}"))
}

fn print(row: &Row) {
    let line = row
        .dumps()
        .or_else(|error| Row::terminal(&error).dumps())
        .unwrap_or_else(|_| r#"{"verdict": "error"}"#.to_owned());
    println!("{line}");
}

fn revisions(request: &Value, folder: &Path) -> Result<Vec<Revision>, String> {
    let listed = request["revisions"]
        .as_array()
        .filter(|listed| !listed.is_empty())
        .ok_or("the request has no revisions")?;
    listed
        .iter()
        .map(|pair| match (pair[0].as_str(), pair[1].as_str()) {
            (Some(module), Some(config)) => {
                Ok(Revision::new(folder.join(module), folder.join(config)))
            }
            _ => Err(format!("not a [module, config] pair: {pair}")),
        })
        .collect()
}

struct Switches {
    image_threads: usize,
    initial_predicate_above: Option<usize>,
}

fn run(path: &Path, switches: &Switches) -> Result<u8, String> {
    let raw = std::fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let request: Value = serde_json::from_slice(&raw).map_err(|error| error.to_string())?;
    let folder = path.parent().unwrap_or_else(|| Path::new("."));
    let options = &request["options"];
    let mut revisions = revisions(&request, folder)?;
    let kind = text(&request, "kind").ok_or("the request has no kind")?;

    if kind == "induction" {
        let mut proof = ObligationRequest::new(revisions.remove(0));
        proof.layout = text(options, "layout");
        proof.candidate = text(options, "candidate");
        proof.property = text(options, "property");
        proof.proof_key = ProofKey::None;
        proof.budget.image_threads = switches.image_threads;
        proof.budget.initial_predicate_above = switches.initial_predicate_above;
        let (status, row) = symbolic::named_induction(&NamedInduction::new(proof));
        print(&row);
        return Ok(ExitStatus::default().code(status, ExitConvention::Tlc));
    }

    let strategy = if kind == "path" {
        let bounds = options["path_bound"]
            .as_array()
            .ok_or("a path request needs `path_bound`")?
            .iter()
            .map(number)
            .collect::<Result<_, _>>()?;
        let k = options.get("k_induction").map(number).transpose()?;
        Strategy::symbolic_path(bounds, k, PathReceipt::new(None, None))
    } else {
        Strategy::Symbolic
    };
    let first = revisions.remove(0);
    let mut check = CheckRequest::new(first.module, first.config, strategy);
    check.revisions.extend(revisions);
    check.mode = match text(options, "property") {
        Some(property) => Mode::PropertyProof { property },
        None if flag(options, "prove_inductive") => Mode::ProveInductive,
        None => Mode::Search,
    };
    check.type_invariant = text(options, "type_invariant");
    check.refine_domains = flag(options, "refine_domains");
    check.ablation.order_by_path = flag(options, "order_by_path");
    check.ablation.single_partition = flag(options, "single_partition");
    check.proof_key = ProofKey::None;
    check.budget.image_threads = switches.image_threads;
    check.budget.initial_predicate_above = switches.initial_predicate_above;
    let mut exit = ExitStatus::default();
    let outcome = symbolic::check(&check, &mut |row| {
        exit.observe(row);
        print(row);
    })
    .map_err(|error| error.message().to_owned())?;
    match outcome {
        Outcome::Done(status) => Ok(exit.code(status, ExitConvention::Tlc)),
        _ => Err("the check did not finish on a symbolic strategy".to_owned()),
    }
}

fn main() -> ExitCode {
    let mut switches = Switches {
        image_threads: 1,
        initial_predicate_above: None,
    };
    let mut request = None;
    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        let mut count = || arguments.next().and_then(|value| value.parse().ok());
        match argument.as_str() {
            "--image-threads" => switches.image_threads = count().unwrap_or(1),
            "--initial-predicate-above" => switches.initial_predicate_above = count(),
            _ => request = Some(PathBuf::from(argument)),
        }
    }
    let Some(request) = request else {
        eprintln!(
            "usage: symbolic_behavior [--image-threads N] [--initial-predicate-above N] REQUEST.json"
        );
        return ExitCode::from(2);
    };
    match run(&request, &switches) {
        Ok(exit) => {
            println!("{{\"exit\": {exit}}}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("symbolic_behavior: {error}");
            ExitCode::from(2)
        }
    }
}
