//! A `VIEW` that drops the common prefix of every log (issue #1848), as
//! the Examples' `MCDistributedReplicatedLog` does: the concrete graph is
//! infinite, and the quotient is certified by shifting, not by masking.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

struct Spec {
    dir: PathBuf,
    file: PathBuf,
}

impl Drop for Spec {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn spec(tag: &str, extra: &str, cfg: &str) -> Spec {
    let dir = std::env::temp_dir().join(format!("dive-view-shift-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("Logs.tla");
    std::fs::write(&file, format!("{MODULE}{extra}\n====\n")).expect("module");
    std::fs::write(dir.join("Logs.cfg"), format!("{CONSTANTS}{cfg}")).expect("cfg");
    Spec { dir, file }
}

fn run(s: &Spec, compat_tlc: bool) -> Value {
    let req = CheckRequest {
        config: Some(s.file.with_extension("cfg")),
        file: s.file.clone(),
        compat_tlc,
        workers: Some(1),
        seed: Some(0),
        max_states: Some(5000),
        ..CheckRequest::default()
    };
    check_file(&req).expect("check runs").to_json()
}

/// The Examples' `DistributedReplicatedLog` with its model's `VIEW`.
const MODULE: &str = "---- MODULE Logs ----
EXTENDS Sequences, SequencesExt, Integers, FiniteSets, FiniteSetsExt
CONSTANT Lag, Servers, Values
VARIABLE cLogs
vars == <<cLogs>>
TypeOK == cLogs \\in [Servers -> Seq(Values)]
Init == cLogs \\in [Servers -> {<< >>}]
Copy(i) ==
    \\E j \\in Servers:
        /\\ Len(cLogs[j]) > Len(cLogs[i])
        /\\ LET L == (Len(cLogs[j]) - Len(cLogs[i]))
           IN  \\E l \\in L-1 .. L:
                    cLogs' = [cLogs EXCEPT ![i] = @ \\o SubSeq(cLogs[j], Len(@) + 1, Len(@) + l)]
Extend(i) ==
    /\\ \\A j \\in Servers: Len(cLogs[j]) \\leq Len(cLogs[i])
    /\\ \\E s \\in BoundedSeq(Values, Lag - Max({Len(cLogs[i]) - Len(cLogs[j]) : j \\in Servers})):
            cLogs' = [cLogs EXCEPT ![i] = @ \\o s]
Next == \\E i \\in Servers: Copy(i) \\/ Extend(i)
Spec == Init /\\ [][Next]_vars /\\ \\A s \\in Servers: WF_vars(Extend(s)) /\\ WF_vars(Copy(s))
Abs(n) == IF n < 0 THEN -n ELSE n
BoundedLag == \\A i, j \\in Servers: Abs(Len(cLogs[i]) - Len(cLogs[j])) <= Lag
AllExtending == \\A s \\in Servers: []<><<IsStrictPrefix(cLogs[s], cLogs'[s])>>_cLogs
InSync == \\A i, j \\in Servers : []<>(cLogs[i] = cLogs[j])
DropCommonPrefix ==
    LET commonPrefixBound == Len(LongestCommonPrefix(Range(cLogs)))
        Drop(seq, idx) == SubSeq(seq, idx + 1, Len(seq))
    IN [ s \\in Servers |-> Drop(cLogs[s], commonPrefixBound) ]
";

const CONSTANTS: &str = "CONSTANTS Servers = {n1, n2, n3}\nValues = {v}\nLag = 3\nVIEW DropCommonPrefix\nSPECIFICATION Spec\n";

#[test]
fn invariants_and_a_holding_property_are_certified_by_shifting() {
    let s = spec(
        "holds",
        "",
        "INVARIANTS TypeOK BoundedLag\nPROPERTY AllExtending\n",
    );
    let d = run(&s, false);
    assert_eq!(d["verdict"], "success", "{d}");
    assert_eq!(d["statistics"]["distinct"], 37, "{d}");
    let s = spec("safety", "", "INVARIANTS TypeOK BoundedLag\n");
    let d = run(&s, false);
    assert_eq!(d["verdict"], "success", "{d}");
}

#[test]
fn the_tlc_profile_refuses_a_length_of_the_dropped_prefix() {
    let s = spec(
        "tlc",
        "",
        "INVARIANTS TypeOK BoundedLag\nPROPERTY AllExtending\n",
    );
    let d = run(&s, true);
    assert_eq!(d["verdict"], "unsupported", "{d}");
    let message = d["message"].as_str().unwrap_or_default();
    assert!(message.contains("32-bit integers"), "{d}");
}

#[test]
fn a_violation_is_reported_with_a_shifted_lasso() {
    let s = spec("violated", "", "PROPERTY InSync\n");
    let d = run(&s, false);
    assert_eq!(d["verdict"], "liveness-violation", "{}", d["message"]);
    assert_eq!(d["statistics"]["distinct"], 37, "{d}");
    let trace = &d["counterexample"]["trace"];
    assert_eq!(trace["shift"]["variable"], "cLogs", "{trace}");
    assert_eq!(trace["version"], 10, "{trace}");
    assert_eq!(
        trace["properties"],
        serde_json::json!(["InSync"]),
        "{trace}"
    );
    // The harness's fresh trace binding validates it too.
    let opts = dive_api::trace::TraceOptions {
        run: Some((0, 0)),
        ..dive_api::trace::TraceOptions::default()
    };
    let spec = dive_api::trace::SpecModel::load(&s.file, &s.file.with_extension("cfg"), &opts)
        .expect("binds");
    let doc = dive_api::trace::TraceDoc::from_json(trace).expect("reads");
    assert_eq!(
        spec.validate(&doc).validation,
        dive_api::trace::Validation::Valid
    );
}

#[test]
fn an_invariant_that_reads_the_prefix_is_not_certified() {
    // True on the quotient's representatives, false once the logs grow.
    let s = spec(
        "reads",
        "Short == \\A s \\in Servers : Len(cLogs[s]) < 7",
        "INVARIANTS Short\nPROPERTY AllExtending\n",
    );
    let d = run(&s, false);
    assert_ne!(d["verdict"], "success", "{d}");
}
