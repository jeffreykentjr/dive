//! Admission, cancellation and purity of the symbolic engine.

use std::path::Path;
use std::sync::Arc;

use dive_symbolic::input::{InputFormat, SymbolicInput};
use dive_symbolic::report::Row;
use dive_symbolic::{Json, Limits, Mode, Options, Session, Status};

fn flag() -> Result<SymbolicInput, String> {
    let analysis = dive_sema::analyze_source(
        "Flag.tla",
        "---- MODULE Flag ----\n\
         VARIABLE on\n\
         Init == on = \"no\"\n\
         Next == on' = IF on = \"no\" THEN \"yes\" ELSE \"no\"\n\
         TypeInvariant == on \\in {\"no\", \"yes\"}\n\
         ====\n",
        &dive_sema::Options::default(),
    );
    let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
    let body = |name: &str| {
        ir.root_def(name)
            .map(|def| ir.def(def).body)
            .ok_or_else(|| format!("no {name}"))
    };
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body("Init")?,
        invariants: vec![("TypeInvariant".to_owned(), body("TypeInvariant")?).into()],
        next: body("Next")?,
        overrides: std::collections::BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: None,
        ir,
    })
}

#[test]
fn every_session_route_checks_the_two_state_model() -> Result<(), String> {
    let input = flag()?;
    let mut options = Options::default();
    for (mode, refine) in [
        (Mode::Search, false),
        (Mode::ProveInductive, false),
        (Mode::Search, true),
        (
            Mode::PropertyProof {
                property: "TypeInvariant".to_owned(),
            },
            false,
        ),
    ] {
        options.mode = mode;
        options.refine_domains = refine;
        let mut session = Session::new(Limits::default());
        let step = session
            .step(&input, &options)
            .map_err(|error| error.to_string())?;
        assert_eq!(session.finish(), Status::Success);
        assert!(step.finding.is_none());
        match options.mode {
            Mode::Search => {
                assert_eq!(
                    step.row.get("verdict").and_then(Json::as_str),
                    Some("success")
                );
                assert_eq!(step.row.get("distinct"), Some(&Json::from(2_u64)));
                assert_eq!(step.row.get("generated"), Some(&Json::from(3_u64)));
                assert_eq!(step.row.get("depth"), Some(&Json::from(2_u64)));
            }
            _ => assert_eq!(
                step.row.get("proof").and_then(Json::as_str),
                Some("inductive-safety")
            ),
        }
    }
    Ok(())
}

#[test]
fn a_canceled_session_stops_before_binding() -> Result<(), String> {
    let input = flag()?;
    let limits = Limits::default().with_cancel(Arc::new(|| true));
    let error = Session::new(limits)
        .step(&input, &Options::default())
        .err()
        .ok_or("a canceled session ran")?;
    assert_eq!(
        Row::terminal(&error).dumps().map_err(|e| e.to_string())?,
        r#"{"verdict": "stopped", "reason": "interrupted"}"#
    );
    Ok(())
}

fn sources(directory: &Path, found: &mut Vec<std::path::PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(directory)? {
        let path = entry?.path();
        if path.is_dir() {
            sources(&path, found)?;
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            found.push(path);
        }
    }
    Ok(())
}

/// ADR 0168: the engine reads no file, clock, environment, subprocess or
/// socket. Paths, deadlines and keys belong to dive-api.
#[test]
fn the_engine_is_pure() -> std::io::Result<()> {
    let mut files = Vec::new();
    sources(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut files,
    )?;
    assert!(files.len() > 60, "found only {} source files", files.len());
    let forbidden = [
        "std::fs",
        "std::env",
        "std::process",
        "std::net",
        "std::time",
        "std::io::stdin",
        "std::io::stdout",
        "std::io::stderr",
        "println!",
        "eprintln!",
        "print!",
        "dbg!",
    ];
    for file in files {
        let text = std::fs::read_to_string(&file)?;
        for (number, line) in text.lines().enumerate() {
            let code = line.trim_start();
            if code.starts_with("//") {
                continue;
            }
            for name in forbidden {
                assert!(
                    !code.contains(name),
                    "{}:{}: the engine may not use {name}",
                    file.display(),
                    number + 1
                );
            }
        }
    }
    Ok(())
}
