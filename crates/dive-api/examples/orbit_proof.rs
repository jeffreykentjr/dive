//! Check an exported `dive-orbit-proof-input-v2` document on stdin.
//!
//! Pass `--layout NAME`, optionally `--memory-mib N`, and two to six
//! carrier atoms. A zero memory budget leaves the read limit unset. This companion to `symbolic_input --orbit-proof` serves
//! the source-bound orbit certificate driver. `--identity` prints the
//! executable's SHA-256 digest as the sole member of a JSON array.

use std::io::{self, Read as _};
use std::process::ExitCode;

use dive_symbolic::bdd::Manager;
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::{Limits, Row, SymbolicInput, orbit};

const USAGE: &str = "Usage: orbit_proof --identity | --layout NAME [--memory-mib N] ATOM ATOM ...";

struct Args {
    identity: bool,
    layout: Option<String>,
    memory_mib: usize,
    atoms: Vec<String>,
}

impl Args {
    fn parse() -> Result<Option<Self>, String> {
        let mut args = Self {
            identity: false,
            layout: None,
            memory_mib: 2048,
            atoms: Vec::new(),
        };
        let mut words = std::env::args_os().skip(1);
        while let Some(word) = words.next() {
            let word = word
                .into_string()
                .map_err(|_| "expected UTF-8 command arguments")?;
            let (option, value) = word
                .split_once('=')
                .map_or((word.as_str(), None), |(name, value)| (name, Some(value)));
            match option {
                "--help" | "-h" if value.is_none() => return Ok(None),
                "--identity" if value.is_none() => args.identity = true,
                "--" if value.is_none() => {
                    for atom in words {
                        args.atoms
                            .push(atom.into_string().map_err(|_| "expected a UTF-8 atom")?);
                    }
                    break;
                }
                "--layout" | "--memory-mib" => {
                    let value = value
                        .map(str::to_owned)
                        .or_else(|| words.next()?.into_string().ok())
                        .ok_or_else(|| format!("{option} requires a value"))?;
                    if option == "--layout" {
                        args.layout = Some(value);
                    } else {
                        args.memory_mib = value.parse().map_err(|_| "invalid memory budget")?;
                    }
                }
                _ if word.starts_with('-') => return Err(format!("unrecognized argument: {word}")),
                _ => args.atoms.push(word),
            }
        }
        Ok(Some(args))
    }
}

fn identity() -> io::Result<String> {
    let executable = std::env::current_exe()?;
    let bytes = std::fs::read(executable)?;
    Ok(format!("[\"{}\"]", dive_symbolic::formats::digest(&bytes)))
}

fn check(args: &Args) -> Result<Row, String> {
    let memory = args
        .memory_mib
        .checked_mul(1 << 20)
        .ok_or("memory budget overflows")?;
    let mut input = Vec::new();
    let limit = if memory == 0 { u64::MAX } else { memory as u64 };
    io::stdin()
        .take(limit.saturating_add(1))
        .read_to_end(&mut input)
        .map_err(|error| error.to_string())?;
    if input.len() as u64 > limit {
        return Err("bound orbit input exceeds the read budget".to_owned());
    }
    let input: SymbolicInput = serde_json::from_slice(&input).map_err(|error| error.to_string())?;
    if let Some(error) = dive_ir::validate::check(&input.ir).into_iter().next() {
        return Err(format!("invalid bound orbit IR: {error}"));
    }
    let mut limits = Limits::default();
    if memory != 0 {
        limits = limits.with_memory_estimate(memory);
    }
    let mut manager = Manager::new(&limits).map_err(|error| error.to_string())?;
    orbit::prove(
        &mut manager,
        &input,
        args.layout.as_deref(),
        &args.atoms,
        &limits,
    )
    .map_err(|error| error.to_string())
}

fn main() -> ExitCode {
    let args = match Args::parse() {
        Ok(Some(args)) => args,
        Ok(None) => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Err(error) => {
            eprintln!("{USAGE}\norbit_proof: {error}");
            return ExitCode::from(2);
        }
    };
    let output = if args.identity {
        identity().map_err(|error| error.to_string())
    } else {
        on_engine_stack(move || check(&args))
            .map_err(|error| error.to_string())
            .and_then(|result| result)
            .and_then(|row| row.dumps().map_err(|error| error.to_string()))
    };
    match output {
        Ok(row) => {
            println!("{row}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("finite orbit proof refused: {error}");
            ExitCode::FAILURE
        }
    }
}
