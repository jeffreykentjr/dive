//! `--strategy occupancy` end to end on the Rust engine: the row format of
//! each kind of result, the counterexample the independent validator
//! replays, support proofs at 8193 owners, `--max-orbits`, and every
//! refusal `occupancy.py` words itself.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Duration;

use dive_api::symbolic::{self, CheckRequest, Json, Mode, Outcome, Row, Status, Strategy};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn scratch(name: &str) -> std::io::Result<Directory> {
    let folder = std::env::temp_dir().join(format!(
        "dive-symbolic-occupancy-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    Ok(Directory(folder))
}

/// Machines that switch on one at a time and never switch off.
const MACHINES: &str = r#"---- MODULE Machines ----
CONSTANT Ids
VARIABLE mode
TypeInvariant == mode \in [Ids -> {"off","on"}]
Init == mode = [i \in Ids |-> "off"]
Next == \E i \in Ids : mode' = [mode EXCEPT ![i] = "on"]
SomeOff == \E i \in Ids : mode[i] = "off"
====
"#;

fn config(ids: &str, invariants: &str) -> String {
    format!(
        "CONSTANT Ids = {{{ids}}}\nINIT Init\nNEXT Next\nINVARIANTS {invariants}\nCHECK_DEADLOCK FALSE\n"
    )
}

/// The module and a configuration of `ids` checking `invariants`.
fn machines(folder: &Path, ids: &str, invariants: &str) -> std::io::Result<CheckRequest> {
    let module = folder.join("Machines.tla");
    let cfg = folder.join("Machines.cfg");
    std::fs::write(&module, MACHINES)?;
    std::fs::write(&cfg, config(ids, invariants))?;
    Ok(CheckRequest::new(module, cfg, Strategy::occupancy(None)))
}

/// The one row of `request`, its status, and the row without the fields
/// that depend on the run (`seconds`) or on the scratch folder.
fn run(request: &CheckRequest) -> Result<(Status, Row, String), Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("unexpected outcome {outcome:?}").into());
    };
    let [row] = rows.as_slice() else {
        return Err(format!("{} rows", rows.len()).into());
    };
    let mut stable = row.clone();
    for key in ["seconds", "module", "config", "trace_file"] {
        stable.remove(key);
    }
    Ok((status, row.clone(), stable.dumps()?))
}

fn keys(row: &Row) -> Vec<&str> {
    row.iter().map(|(key, _)| key).collect()
}

#[test]
fn a_complete_search_reports_exact_counts_in_the_occupancy_format() -> Checked {
    let folder = scratch("success")?;
    let request = machines(&folder.0, "a, b", "TypeInvariant")?;
    let (status, row, stable) = run(&request)?;
    assert_eq!(status, Status::Success);
    assert_eq!(
        stable,
        r#"{"verdict": "success", "distinct": 4, "generated": 9, "distinct_decimal": "4", "generated_decimal": "9", "depth": 3, "occupancies": 3, "invariants": ["TypeInvariant"], "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );
    assert_eq!(
        keys(&row)[8..],
        ["format", "module", "config", "seconds", "profile"],
        "the envelope follows the result fields"
    );
    assert_eq!(
        row.get("module"),
        Some(&Json::from(
            request.revisions[0].module.to_string_lossy().as_ref()
        ))
    );
    Ok(())
}

#[test]
fn a_violation_is_validated_and_written_to_the_trace_file() -> Checked {
    let folder = scratch("violation")?;
    let mut request = machines(&folder.0, "a, b", "TypeInvariant SomeOff")?;
    let (status, row, stable) = run(&request)?;
    assert_eq!(status, Status::Violation);
    assert_eq!(
        keys(&row),
        [
            "verdict",
            "depth",
            "ending",
            "trace",
            "trace_validated",
            "format",
            "module",
            "config",
            "seconds",
            "profile"
        ]
    );
    assert!(stable.starts_with(
        r#"{"verdict": "invariant-violation", "depth": 3, "ending": {"kind": "invariant", "name": "SomeOff"}, "trace": {"format": "dive-trace", "version": 1, "variables": ["mode"], "states": [{"values": {"mode": {"fcn": [[{"model": "a"}, "off"], [{"model": "b"}, "off"]]}}}, {"values": {"mode": {"fcn": [[{"model": "a"}, "on"], [{"model": "b"}, "off"]]}}, "action": {"name": "#
    ));

    let inline = serde_json::from_str::<serde_json::Value>(&stable)?["trace"].clone();
    let steps = inline["states"].as_array().ok_or("expected trace states")?;
    assert_eq!(steps.len(), 3);
    for state in &steps[1..] {
        let label = &state["action"];
        assert!(
            label["name"].as_str().is_some_and(|name| !name.is_empty()),
            "{label}"
        );
        assert!(
            label["location"]
                .as_str()
                .is_some_and(|s| s.contains("module Machines")),
            "{label}"
        );
    }
    let trace = folder.0.join("witness.json");
    request.trace = Some(trace.clone());
    let (status, row, stable) = run(&request)?;
    assert_eq!(status, Status::Violation);
    assert_eq!(
        stable,
        r#"{"verdict": "invariant-violation", "depth": 3, "ending": {"kind": "invariant", "name": "SomeOff"}, "trace_validated": true, "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );
    assert_eq!(keys(&row)[3..5], ["trace_file", "trace_validated"]);
    assert_eq!(
        row.get("trace_file"),
        Some(&Json::from(trace.to_string_lossy().as_ref()))
    );
    let written = std::fs::read_to_string(&trace)?;
    assert_eq!(serde_json::from_str::<serde_json::Value>(&written)?, inline);
    assert!(written.starts_with(r#"{"format": "dive-trace", "version": 1, "variables": ["mode"]"#));
    assert!(written.ends_with("}\n"));
    Ok(())
}

#[test]
fn max_orbits_stops_the_search_without_counts() -> Checked {
    let folder = scratch("orbits")?;
    let mut request = machines(&folder.0, "a, b", "TypeInvariant")?;
    request.strategy = Strategy::occupancy(Some(1));
    let (status, _, stable) = run(&request)?;
    assert_eq!(status, Status::Stopped);
    assert_eq!(
        stable,
        r#"{"verdict": "stopped", "reason": "occupancy limit", "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );
    Ok(())
}

#[test]
fn a_deadline_ends_with_the_bare_stop_row() -> Checked {
    let folder = scratch("deadline")?;
    let mut request = machines(&folder.0, "a, b", "TypeInvariant")?;
    request.budget.time_limit = Some(Duration::ZERO);
    let (status, row, _) = run(&request)?;
    assert_eq!(status, Status::Stopped);
    assert_eq!(
        row.dumps()?,
        r#"{"verdict": "stopped", "reason": "time limit", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"}"#
    );
    Ok(())
}

#[test]
fn support_proofs_hold_at_8193_owners_where_exact_search_refuses() -> Checked {
    let folder = scratch("wide")?;
    let mut ids = String::new();
    for owner in 0..8193 {
        if owner > 0 {
            ids.push_str(", ");
        }
        write!(ids, "x{owner}")?;
    }
    let mut request = machines(&folder.0, &ids, "TypeInvariant")?;
    let (status, _, stable) = run(&request)?;
    assert_eq!(status, Status::Unsupported);
    assert_eq!(
        stable,
        r#"{"verdict": "unsupported", "reason": "exact search owner count exceeds 8192", "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );

    request.mode = Mode::ProveInductive;
    let (status, row, stable) = run(&request)?;
    assert_eq!(status, Status::Success);
    assert_eq!(
        stable,
        r#"{"proof": "inductive-safety", "failed_obligation": null, "predicate_format": "dive-occupancy-support-v1", "invariants": ["TypeInvariant"], "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );
    assert!(row.get("distinct").is_none() && row.get("verdict").is_none());

    // The closure of the small model verifies at the wide one.
    let small = scratch("wide-small")?;
    let mut writer = machines(&small.0, "a, b", "TypeInvariant")?;
    let support = folder.0.join("support.json");
    writer.write_predicate = Some(support.clone());
    let (status, _, stable) = run(&writer)?;
    assert_eq!(status, Status::Success);
    assert!(stable.contains(r#""predicate_format": "dive-occupancy-support-v1""#));
    assert_eq!(
        std::fs::read_to_string(&support)?,
        "{\"format\":\"dive-occupancy-support-v1\",\"statuses\":[\"off\",\"on\"],\"masks\":[1,2,3]}\n"
    );
    request.mode = Mode::Search;
    request.verify_predicate = Some(support);
    let (status, _, stable) = run(&request)?;
    assert_eq!(status, Status::Success);
    assert!(stable.starts_with(r#"{"proof": "inductive-safety", "failed_obligation": null"#));
    Ok(())
}

#[test]
fn population_proofs_bind_source_actions_beyond_the_export_limit() -> Checked {
    let folder = scratch("wide-actions")?;
    let ids = (0..1025)
        .map(|i| format!("p{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut request = machines(&folder.0, &ids, "TypeInvariant Always")?;
    let revision = request.revisions.first().ok_or("missing revision")?;
    // 64 identical branches with 1,025 owners have 65,600 concrete action
    // instances. Occupancy checks them over the two statuses instead.
    let arm = MACHINES
        .lines()
        .find_map(|line| line.strip_prefix("Next == "))
        .ok_or("no action")?;
    let branches = vec![arm; 64].join("\n        \\/ ");
    let source = MACHINES.replace(
        &format!("Next == {arm}"),
        &format!("Always == TRUE\nASSUME Ids # {{}}\nNext == \\/ {branches}"),
    );
    std::fs::write(&revision.module, &source)?;
    let Err(reason) =
        symbolic::export_revision(revision, symbolic::InputFormat::Safety, request.profile())
    else {
        return Err("ordinary export lost its action limit".into());
    };
    assert!(
        reason
            .message()
            .contains("next-state action expansion limit"),
        "{reason}"
    );
    assert!(matches!(request.startup(revision), symbolic::Startup::Warnings(w) if w.len() == 1));
    request.mode = Mode::ProveInductive;
    let (status, row, _) = run(&request)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(row.get("proof"), Some(&Json::from("inductive-safety")));
    std::fs::write(&revision.config, config(&ids, "TypeInvariant SomeOff"))?;
    let (status, row, _) = run(&request)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(row.get("failed_obligation"), Some(&Json::from("SomeOff")));
    std::fs::write(&revision.module, source.replace("Ids # {}", "Ids = {}"))?;
    let (status, row, _) = run(&request)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("verdict"), Some(&Json::from("assumption-failure")));
    Ok(())
}

#[test]
fn an_inconclusive_proof_names_the_failed_obligation() -> Checked {
    let folder = scratch("inconclusive")?;
    let mut request = machines(&folder.0, "a, b", "TypeInvariant SomeOff")?;
    request.mode = Mode::ProveInductive;
    let (status, _, stable) = run(&request)?;
    assert_eq!(status, Status::Unsupported);
    assert_eq!(
        stable,
        r#"{"proof": "inconclusive", "failed_obligation": "SomeOff", "predicate_format": "dive-occupancy-support-v1", "invariants": ["TypeInvariant", "SomeOff"], "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );

    request.mode = Mode::Search;
    let support = folder.0.join("support.json");
    request.verify_predicate = Some(support.clone());
    for (file, failed) in [
        (
            None,
            "invalid support predicate: support predicate must be a regular file",
        ),
        (
            Some(r#"{"format":"dive-occupancy-support-v1","statuses":["on","off"],"masks":[]}"#),
            "Init inclusion",
        ),
        (
            Some(r#"{"format":"dive-occupancy-support-v1","statuses":["??","off"],"masks":[]}"#),
            "invalid support predicate: support predicate status labels differ",
        ),
        (
            Some(r#"{"format":"dive-occupancy-support-v1","statuses":["off","on"],"masks":[1,1]}"#),
            "invalid support predicate: invalid or duplicate support mask",
        ),
    ] {
        if let Some(text) = file {
            std::fs::write(&support, text)?;
        }
        let (status, row, _) = run(&request)?;
        assert_eq!(status, Status::Unsupported, "{failed}");
        assert_eq!(row.get("proof"), Some(&Json::from("inconclusive")));
        assert_eq!(row.get("failed_obligation"), Some(&Json::from(failed)));
    }
    // A directory is not a regular file either.
    request.verify_predicate = Some(folder.0.clone());
    let (_, row, _) = run(&request)?;
    assert_eq!(
        row.get("failed_obligation"),
        Some(&Json::from(
            "invalid support predicate: support predicate must be a regular file"
        ))
    );
    Ok(())
}

#[test]
fn refusals_carry_the_occupancy_envelope() -> Checked {
    let folder = scratch("refusals")?;
    // The exporter's refusal.
    let missing = CheckRequest::new(
        folder.0.join("Missing.tla"),
        folder.0.join("Missing.cfg"),
        Strategy::occupancy(None),
    );
    let (status, row, _) = run(&missing)?;
    assert_eq!(status, Status::Unsupported);
    let Some(Json::Str(reason)) = row.get("reason") else {
        return Err("no reason".into());
    };
    assert!(reason.starts_with("bound exporter: "), "{reason}");
    assert_eq!(
        row.get("format"),
        Some(&Json::from("dive-occupancy-report-v1"))
    );

    // An admission refusal, and a layout invariant that is not configured.
    let mut request = machines(&folder.0, "a, b", "TypeInvariant")?;
    request.type_invariant = Some("Bounds".to_owned());
    let (status, _, stable) = run(&request)?;
    assert_eq!(status, Status::Unsupported);
    assert_eq!(
        stable,
        r#"{"verdict": "unsupported", "reason": "expected a configured table type invariant named Bounds", "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );
    Ok(())
}

#[test]
fn an_output_may_not_be_a_module_the_specification_extends() -> Checked {
    let folder = scratch("alias")?;
    let base = folder.0.join("Base.tla");
    std::fs::write(&base, MACHINES.replace("Machines", "Base"))?;
    let module = folder.0.join("Main.tla");
    std::fs::write(&module, "---- MODULE Main ----\nEXTENDS Base\n====\n")?;
    let cfg = folder.0.join("Main.cfg");
    std::fs::write(&cfg, config("a, b", "TypeInvariant SomeOff"))?;
    let mut request = CheckRequest::new(module, cfg, Strategy::occupancy(None));
    request.trace = Some(base.clone());
    let (status, _, stable) = run(&request)?;
    assert_eq!(status, Status::Unsupported);
    assert_eq!(
        stable,
        r#"{"verdict": "unsupported", "reason": "output path aliases a source module", "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );
    assert_eq!(
        std::fs::read_to_string(&base)?,
        MACHINES.replace("Machines", "Base")
    );
    Ok(())
}

#[test]
fn a_witness_over_16_mib_stops_before_validation() -> Checked {
    let folder = scratch("witness")?;
    // An owner with a 6 MiB name, named in each of the three states.
    let long = format!("a{}", "x".repeat(6 << 20));
    let request = machines(&folder.0, &format!("{long}, b"), "TypeInvariant SomeOff")?;
    let (status, _, stable) = run(&request)?;
    assert_eq!(status, Status::Stopped);
    assert_eq!(
        stable,
        r#"{"verdict": "stopped", "reason": "concrete witness exceeds 16 MiB", "format": "dive-occupancy-report-v1", "profile": "dive"}"#
    );
    Ok(())
}

/// The support closure over-approximates: here it reaches a support without
/// `"a"` that no run does, so it is no certificate and no file is written.
#[test]
fn a_support_closure_that_is_not_inductive_is_not_written() -> Checked {
    let folder = scratch("closure")?;
    let module = folder.0.join("M.tla");
    let cfg = folder.0.join("M.cfg");
    std::fs::write(
        &module,
        r#"---- MODULE M ----
CONSTANT Ids
VARIABLE t
TypeInvariant == t \in [Ids -> {"a","b","c"}]
Init == t = [i \in Ids |-> "a"]
Next == \E i \in Ids :
  \/ /\ t[i] = "a"
     /\ \A j \in Ids : t[j] = "a"
     /\ t' = [t EXCEPT ![i] = "b"]
  \/ /\ t[i] = "a"
     /\ \A j \in Ids : t[j] # "c"
     /\ t' = [t EXCEPT ![i] = "c"]
HasA == \E j \in Ids : t[j] = "a"
====
"#,
    )?;
    std::fs::write(&cfg, config("x, y, z", "TypeInvariant HasA"))?;
    let mut request = CheckRequest::new(module, cfg, Strategy::occupancy(None));
    let support = folder.0.join("support.json");
    request.write_predicate = Some(support.clone());
    let (status, row, _) = run(&request)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(row.get("predicate_not_written"), Some(&Json::from("HasA")));
    assert_eq!(row.get("predicate_format"), None);
    assert!(!support.exists());
    Ok(())
}
