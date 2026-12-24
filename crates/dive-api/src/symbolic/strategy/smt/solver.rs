//! Running the solver on one transcript.
//!
//! By default the transcript goes to `sail runtime execute`; `--solver` names
//! a Z3-compatible binary instead. Both are given the same resource limit,
//! and either is stopped when the check's budget is.

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::Duration;

use dive_smt::Answer;
use dive_symbolic::Error;
use dive_symbolic::limits::Limits;
use serde_json::{Value, json};

/// The solver's `rlimit` for each `(check-sat)`. At the limit the answer is
/// `unknown`.
pub(super) const RESOURCE_LIMIT: u64 = 4_000_000_000;
/// The longest transcript sent to a solver.
const INPUT_BYTES: usize = 16 * 1024 * 1024;
/// How long Sail lets one query run.
const WALL_TIME_MS: u64 = 300_000;
const OUTPUT_BYTES: u64 = 1024 * 1024;

/// What a solver said about a transcript.
pub(super) struct Reply {
    /// One answer per `(check-sat)` it answered, in order.
    pub answers: Vec<Answer>,
    /// Its whole output.
    pub text: String,
}

/// The program that solves.
pub(super) enum Solver {
    /// `sail runtime execute`, with `sail` found on `PATH`.
    Sail,
    /// A Z3-compatible binary.
    Direct(PathBuf),
}

impl Solver {
    pub(super) fn name(&self) -> String {
        match self {
            Self::Sail => "sail".to_owned(),
            Self::Direct(path) => path.to_string_lossy().into_owned(),
        }
    }

    pub(super) fn solve(&self, script: &str, limits: &Limits) -> Result<Reply, Error> {
        if script.len() > INPUT_BYTES {
            return Err(Error::refusal(
                "the SMT transcript is larger than 16 MiB; use a smaller bound or model",
            ));
        }
        let text = match self {
            Self::Sail => through_sail(script, limits)?,
            Self::Direct(path) => {
                let mut command = Command::new(path);
                command.args(["-smt2", "-in", &format!("rlimit={RESOURCE_LIMIT}")]);
                run(command, script, limits)?
            }
        };
        if let Some(line) = rejection(&text) {
            return Err(Error::Bug(format!(
                "the solver rejected a transcript: {line}"
            )));
        }
        let answers = text.lines().filter_map(answer).collect();
        Ok(Reply { answers, text })
    }
}

/// The first line on which the solver reports an error.
fn rejection(text: &str) -> Option<&str> {
    text.lines()
        .find(|line| line.trim_start().starts_with("(error"))
}

fn answer(line: &str) -> Option<Answer> {
    match line.trim() {
        "sat" => Some(Answer::Sat),
        "unsat" => Some(Answer::Unsat),
        "unknown" => Some(Answer::Unknown),
        _ => None,
    }
}

/// The standard output of `command` given `input`.
fn run(mut command: Command, input: &str, limits: &Limits) -> Result<String, Error> {
    let program = command.get_program().to_string_lossy().into_owned();
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|error| {
            Error::refusal(format!(
                "cannot run the SMT solver `{program}`: {error}; install Sail or pass --solver PATH"
            ))
        })?;
    let stdin = child.stdin.take();
    let input = input.to_owned();
    // A solver that exits early closes its input; its output says why.
    let writer = thread::spawn(move || stdin.map(|mut stdin| stdin.write_all(input.as_bytes())));
    let stdout = child.stdout.take();
    let reader = thread::spawn(move || {
        let mut text = String::new();
        stdout.map(|mut stdout| stdout.read_to_string(&mut text).map(|_| text))
    });
    let failed = |what: &str| Error::refusal(format!("the SMT solver `{program}` {what}"));
    loop {
        if let Err(stop) = limits.check() {
            let _ = child.kill();
            let _ = child.wait();
            return Err(stop);
        }
        if child
            .try_wait()
            .map_err(|_| failed("could not be awaited"))?
            .is_some()
        {
            break;
        }
        thread::sleep(Duration::from_millis(10));
    }
    let _ = writer.join();
    match reader.join() {
        Ok(Some(Ok(text))) => Ok(text),
        _ => Err(failed("wrote output that could not be read")),
    }
}

/// The solver output inside Sail's response to one query.
fn through_sail(script: &str, limits: &Limits) -> Result<String, Error> {
    let request = json!({"version": 1, "input": {"kind": "smt", "queries": [{
        "obligation_id": "dive",
        "requirement_ids": ["safety"],
        "backend": "z3",
        "script": script,
        "limits": {
            "resource_limit": RESOURCE_LIMIT,
            "wall_time_ms": WALL_TIME_MS,
            "input_bytes": INPUT_BYTES,
            "output_bytes": OUTPUT_BYTES,
        },
    }]}});
    let file = RequestFile::write(&request.to_string())?;
    let mut command = Command::new("sail");
    command
        .args(["runtime", "execute", "--file"])
        .arg(&file.path);
    let response = run(command, "", limits)?;
    sail_output(&response)
}

/// The solver's output of the one result, which Sail gives as bytes, or why
/// there is none.
fn sail_output(response: &str) -> Result<String, Error> {
    let value: Value = serde_json::from_str(response)
        .map_err(|_| Error::refusal("`sail runtime execute` returned no JSON response"))?;
    let result = &value["output"]["results"][0];
    let bytes: Option<Vec<u8>> = result["stdout"].as_array().and_then(|bytes| {
        bytes
            .iter()
            .map(|byte| byte.as_u64().and_then(|byte| u8::try_from(byte).ok()))
            .collect()
    });
    match bytes {
        Some(bytes) => Ok(String::from_utf8_lossy(&bytes).into_owned()),
        None => Err(Error::refusal(format!(
            "`sail runtime execute` ran no query: {}",
            result["error"]
        ))),
    }
}

/// A request file in a directory of its own, removed on drop.
struct RequestFile {
    directory: PathBuf,
    path: PathBuf,
}

impl RequestFile {
    fn write(text: &str) -> Result<Self, Error> {
        let failed = |error: std::io::Error| {
            Error::refusal(format!("cannot write the solver request: {error}"))
        };
        let directory = fresh_directory(&std::env::temp_dir()).map_err(failed)?;
        let file = Self {
            path: directory.join("request.json"),
            directory,
        };
        std::fs::write(&file.path, text).map_err(failed)?;
        Ok(file)
    }
}

impl Drop for RequestFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

/// A directory that did not exist before, under `parent`.
fn fresh_directory(parent: &Path) -> std::io::Result<PathBuf> {
    let mut attempt = 0_u32;
    loop {
        let path = parent.join(format!("dive-smt-{}-{attempt}", std::process::id()));
        match std::fs::create_dir(&path) {
            Ok(()) => return Ok(path),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists && attempt < 1000 => {
                attempt += 1;
            }
            Err(error) => return Err(error),
        }
    }
}

#[cfg(test)]
mod tests {
    use dive_smt::Answer;

    use super::{answer, rejection, sail_output};

    #[test]
    fn an_indented_error_is_a_rejection() {
        assert!(rejection("unsat\n  (error \"line 1\")\n").is_some());
        assert!(rejection("unsat\n").is_none());
    }

    #[test]
    fn only_answer_lines_count() {
        let lines = ["sat", "unsat", "unknown", "((c1 sat))", "timeout"];
        let answers: Vec<_> = lines.into_iter().filter_map(answer).collect();
        assert_eq!(answers, [Answer::Sat, Answer::Unsat, Answer::Unknown]);
    }

    #[test]
    fn a_sail_response_without_output_is_an_error() {
        let response = r#"{"output": {"results": [{"stdout": [117, 110, 115, 97, 116, 10]}]}}"#;
        assert_eq!(sail_output(response).ok().as_deref(), Some("unsat\n"));
        for response in ["", "{}", r#"{"output": {"results": [{"error": "limit"}]}}"#] {
            assert!(sail_output(response).is_err(), "{response}");
        }
    }
}
