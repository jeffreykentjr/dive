//! Constructive generation chooses among all members of `S` in `x' \in S`,
//! and `--constructive-init` among those of `x \in S` (#3002).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use dive_api::{KEEP_ALL_TRACES, SimulateRequest, simulate_file};
use serde_json::Value;

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn model(init: &str, next: &str, cfg: &str) -> Result<Scratch> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let directory = std::env::temp_dir().join(format!(
        "dive-membership-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir(&directory)?;
    let scratch = Scratch(directory);
    std::fs::write(
        scratch.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLES x, y\n\
             Init == {init}\nNext == {next}\nInv == x # 2\n====\n"
        ),
    )?;
    std::fs::write(
        scratch.0.join("M.cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}"),
    )?;
    Ok(scratch)
}

/// `traces` runs of one step, with 1 and 4 workers.
fn run(directory: &Path, tlc: bool, init: bool, traces: u64) -> Result<Value> {
    let mut reports = Vec::new();
    for workers in [1, 4] {
        let mut request = SimulateRequest::default();
        request.file = directory.join("M.tla");
        request.config = Some(directory.join("M.cfg"));
        request.compat_tlc = tlc;
        request.generation = !init;
        request.constructive_init = init;
        request.seed = Some(3);
        request.traces = traces;
        request.keep_traces = Some(KEEP_ALL_TRACES);
        request.depth = Some(2);
        request.workers = Some(workers);
        reports.push(simulate_file(&request)?.to_json());
    }
    let same = |report: &Value| {
        [
            "result",
            "violation",
            "error",
            "message",
            "statistics",
            "traces",
        ]
        .map(|key| report[key].clone())
    };
    assert_eq!(same(&reports[0]), same(&reports[1]));
    Ok(reports.swap_remove(0))
}

/// The values of `x` and `y` in state `at` of each trace.
fn reached(report: &Value, at: usize) -> Result<BTreeSet<String>> {
    let mut found = BTreeSet::new();
    for trace in report["traces"].as_array().ok_or("traces")? {
        assert_eq!(trace["validation"]["result"], "valid", "{trace}");
        let state = &trace["document"]["states"][at]["values"];
        assert!(state.is_object(), "{trace}");
        found.insert(state.to_string());
    }
    Ok(found)
}

/// A set and its number of members.
const SETS: [(&str, usize); 17] = [
    ("0..3", 4),
    ("{0, 1, 2, 3}", 4),
    ("{\"a\", \"b\", \"c\"}", 3),
    ("{k \\in 0..5 : k % 2 = 1}", 3),
    ("{k * k : k \\in 0..3}", 4),
    ("(0..2) \\cup {7, 8}", 5),
    ("(0..5) \\ {1, 4}", 4),
    ("UNION {{1, 2}, {2, 3}}", 3),
    ("[1..2 -> 0..2]", 9),
    ("[a : 0..2, b : {\"u\", \"v\"}]", 6),
    ("(0..2) \\X {5, 6}", 6),
    ("SUBSET (1..3)", 8),
    ("{s \\in SUBSET (1..4) : Cardinality(s) = 2}", 6),
    ("{s \\in SUBSET (0..3) : \\A e \\in s : e > 0}", 8),
    ("{f \\in [1..2 -> 0..2] : f[1] < f[2]}", 3),
    ("[1..2 -> SUBSET {1, 2}]", 16),
    ("2147483646..2147483649", 4),
];

#[test]
fn every_member_can_be_chosen() -> Result {
    for (set, members) in SETS {
        for tlc in [false, true] {
            if tlc && set.contains("2147483649") {
                continue;
            }
            for init in [false, true] {
                let step = format!("x' \\in {set} /\\ y' = y");
                let stay = "UNCHANGED <<x, y>>".to_owned();
                let scratch = if init {
                    model(&format!("x \\in {set} /\\ y = 0"), &stay, "")?
                } else {
                    model(
                        &format!("x = (CHOOSE e \\in {set} : TRUE) /\\ y = 0"),
                        &step,
                        "",
                    )?
                };
                let report = run(&scratch.0, tlc, init, 200)?;
                assert_eq!(report["result"], "sampled", "{set}: {report}");
                let found = reached(&report, usize::from(!init))?;
                assert_eq!(found.len(), members, "{set} init={init}: {found:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn memberships_of_one_action_are_chosen_together() -> Result {
    for (next, states) in [
        ("x' \\in 0..2 /\\ y' \\in 0..2", 9),
        ("x' \\in 1..3 /\\ y' \\in 1..x'", 6),
        ("\\E s \\in {{1, 2}, {5}} : x' \\in s /\\ y' = 0", 3),
        ("(x' \\in 1..2 \\/ x' \\in 5..6) /\\ y' = 0", 4),
        ("x' \\in 0..3 /\\ x' \\in 2..5 /\\ y' = 0", 2),
        ("x' = 3 /\\ x' \\in 0..5 /\\ y' = 0", 1),
        ("x' \\in 0..5 /\\ x' > 3 /\\ y' = 0", 2),
        ("LET s == 0..3 IN x' \\in s /\\ y' = 0", 4),
        ("IF y = 0 THEN x' \\in 0..3 /\\ y' = 0 ELSE FALSE", 4),
        ("[x' \\in 0..3 /\\ y' = 0]_<<x, y>>", 5),
        ("[x' = 5]_x /\\ y' = 1", 2),
    ] {
        let scratch = model("x = 9 /\\ y = 0", next, "")?;
        for tlc in [false, true] {
            let report = run(&scratch.0, tlc, false, 200)?;
            assert_eq!(report["result"], "sampled", "{next}: {report}");
            let found = reached(&report, 1)?;
            assert_eq!(found.len(), states, "{next}: {found:?}");
        }
    }
    Ok(())
}

/// The other members are tried before a step or `Init` has no result.
#[test]
fn a_rejected_member_leaves_the_others() -> Result {
    for (start, set, holds, deadlock) in [
        ("9", "0..9", "x' = 7", false),
        ("<<9, 9>>", "[1..2 -> 0..3]", "x' = <<3, 0>>", false),
        ("{9}", "SUBSET (1..4)", "x' = {2, 3}", false),
        ("9", "0..9", "x' = 10", true),
        ("<<9, 9>>", "[1..2 -> 0..3]", "x' = <<4, 0>>", true),
        ("{9}", "SUBSET (1..4)", "x' = {5}", true),
        ("9", "{}", "TRUE", true),
        ("9", "[1..2 -> {}]", "TRUE", true),
    ] {
        let next = format!("x' \\in {set} /\\ {holds} /\\ y' = y");
        let scratch = model(&format!("x = {start} /\\ y = 0"), &next, "")?;
        let report = run(&scratch.0, false, false, 20)?;
        let result = if deadlock { "violation" } else { "sampled" };
        assert_eq!(report["result"], result, "{next}: {report}");
        let init = format!("x \\in {set} /\\ {} /\\ y = 0", holds.replace('\'', ""));
        let scratch = model(&init, "UNCHANGED <<x, y>>", "")?;
        let report = run(&scratch.0, false, true, 20)?;
        let result = if deadlock {
            "evaluation-error"
        } else {
            "sampled"
        };
        assert_eq!(report["result"], result, "{init}: {report}");
    }
    Ok(())
}

/// No component of a set keeps its start longer than the others, so members
/// that differ only in a component are equally likely behind a filter.
#[test]
fn members_behind_a_filter_are_equally_likely() -> Result {
    for (start, set, holds, members) in [
        (
            "{}",
            "{s \\in SUBSET (1..12) : Cardinality(s) = 1}",
            "TRUE",
            12,
        ),
        ("{}", "SUBSET (1..10)", "Cardinality(x') = 1", 10),
        (
            "[i \\in 1..6 |-> 0]",
            "[1..6 -> 0..1]",
            "Cardinality({i \\in 1..6 : x'[i] = 1}) = 1",
            6,
        ),
    ] {
        let next = format!("x' \\in {set} /\\ {holds} /\\ y' = y");
        let scratch = model(&format!("x = {start} /\\ y = 0"), &next, "")?;
        let traces = 200 * members;
        let report = run(&scratch.0, false, false, traces)?;
        assert_eq!(report["result"], "sampled", "{next}: {report}");
        let mut seen = std::collections::BTreeMap::new();
        for trace in report["traces"].as_array().ok_or("traces")? {
            let value = trace["document"]["states"][1]["values"].to_string();
            *seen.entry(value).or_insert(0_u64) += 1;
        }
        assert_eq!(seen.len() as u64, members, "{next}: {seen:?}");
        assert!(
            seen.values().all(|&times| (140..=260).contains(&times)),
            "{next}: {seen:?}"
        );
    }
    Ok(())
}

#[test]
fn a_violation_behind_a_later_member_is_found() -> Result {
    for init in [false, true] {
        let scratch = if init {
            model(
                "x \\in 0..3 /\\ y = 0",
                "UNCHANGED <<x, y>>",
                "INVARIANT Inv\n",
            )?
        } else {
            model(
                "x = 9 /\\ y = 0",
                "x' \\in 0..3 /\\ y' = y",
                "INVARIANT Inv\n",
            )?
        };
        for tlc in [false, true] {
            let report = run(&scratch.0, tlc, init, 200)?;
            assert_eq!(report["result"], "violation", "{report}");
            assert_eq!(report["traces"][0]["validation"]["result"], "valid");
        }
    }
    Ok(())
}

/// A set too large to build is chosen from by its components.
#[test]
fn a_large_set_is_not_built() -> Result {
    let scratch = model(
        "x = [k \\in 1..12 |-> 0] /\\ y = {}",
        "x' \\in [1..12 -> 0..9] /\\ y' \\in SUBSET (1..20)",
        "",
    )?;
    let report = run(&scratch.0, false, false, 50)?;
    assert_eq!(report["result"], "sampled", "{report}");
    assert_eq!(reached(&report, 1)?.len(), 50);
    Ok(())
}

/// A finite set beside one that is sampled keeps all its members.
#[test]
fn a_membership_beside_a_sampled_set_is_chosen() -> Result {
    let step = "x' \\in 0..2 /\\ y' \\in Nat";
    for (init, next, constructed) in [
        ("x = 9 /\\ y = 0", step, false),
        ("x \\in 0..2 /\\ y \\in Nat", "UNCHANGED <<x, y>>", true),
        (
            "x = 9 /\\ y = [a |-> 0, b |-> 0]",
            "x' \\in 0..2 /\\ y' \\in [a : Nat, b : 0..1]",
            false,
        ),
    ] {
        let scratch = model(init, next, "")?;
        let report = run(&scratch.0, false, constructed, 200)?;
        assert_eq!(report["result"], "sampled", "{init} {next}: {report}");
        let found = reached(&report, usize::from(!constructed))?;
        for member in 0..=2 {
            let value = format!("\"x\":{member}");
            let with = found.iter().filter(|state| state.contains(&value)).count();
            assert!(with > 1, "{next}: x = {member} in {with} of {found:?}");
        }
    }
    Ok(())
}
