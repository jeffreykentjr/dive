//! Simulation phase S3 (ADR 0162 §4): temporal `PROPERTY` on sampled
//! traces, against the pinned TLC receipts in
//! `crates/dive-sim/tests/fixtures/temporal/oracle.json`. Every reported
//! counterexample is independently validated, the report is the same at 1
//! and 4 workers, and simulation never reports that a property holds.

use dive_api::{SimulateRequest, simulate_file};
use serde_json::{Value, json};
use std::path::PathBuf;

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Removes a per-test scratch directory.
struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn oracle() -> Result<Value> {
    Ok(serde_json::from_str(include_str!(
        "../../dive-sim/tests/fixtures/temporal/oracle.json"
    ))?)
}

fn case(oracle: &Value, id: &str) -> Result<Value> {
    oracle["cases"]
        .as_array()
        .and_then(|cases| cases.iter().find(|case| case["id"] == id))
        .cloned()
        .ok_or_else(|| format!("no oracle case {id}").into())
}

/// Writes `module` from the temporal fixtures with configuration `cfg`.
fn fixture(module: &str, cfg: &str) -> Result<(Scratch, PathBuf)> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let source = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../dive-sim/tests/fixtures/temporal")
        .join(format!("{module}.tla"));
    let directory = std::env::temp_dir().join(format!(
        "dive-sim-s3-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir(&directory)?;
    let file = directory.join(format!("{module}.tla"));
    std::fs::write(&file, std::fs::read_to_string(source)?)?;
    std::fs::write(file.with_extension("cfg"), cfg)?;
    Ok((Scratch(directory), file))
}

/// The request a receipt's flags describe; `num` is the total trace count.
fn request(case: &Value, file: PathBuf, compat_tlc: bool) -> Result<SimulateRequest> {
    let flags: Vec<&str> = case["flags"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect();
    let after = |flag: &str| {
        flags
            .iter()
            .position(|f| *f == flag)
            .and_then(|i| flags.get(i + 1))
            .copied()
    };
    Ok({
        let mut built = SimulateRequest::default();
        built.file = file;
        built.compat_tlc = compat_tlc;
        built.seed = Some(1);
        built.traces = after("-simulate")
            .and_then(|num| num.strip_prefix("num="))
            .ok_or("num")?
            .parse()?;
        built.depth = Some(after("-depth").ok_or("depth")?.parse()?);
        built.no_deadlock = flags.contains(&"-deadlock");
        built
    })
}

fn comparable(report: &Value) -> Value {
    let mut report = report.clone();
    if let Some(options) = report["options"].as_object_mut() {
        options.remove("workers_requested");
        options.remove("workers_used");
        options.remove("budget");
    }
    if let Some(map) = report.as_object_mut() {
        map.remove("budget");
        map.remove("resources");
    }
    report
}

/// Runs at 1 and 4 workers, asserts the reports agree, and checks that
/// every kept trace validated and nothing claims a proof.
fn run(request: &SimulateRequest) -> Result<Value> {
    let one = simulate_file(&{
        let mut built = request.clone();
        built.workers = Some(1);
        built
    })?
    .to_json();
    let four = simulate_file(&{
        let mut built = request.clone();
        built.workers = Some(4);
        built
    })?
    .to_json();
    assert_eq!(comparable(&four), comparable(&one), "4 workers");
    assert_eq!(one["model_proved"], false, "{one}");
    for trace in one["traces"].as_array().into_iter().flatten() {
        assert_eq!(trace["validation"]["result"], "valid", "{one}");
    }
    Ok(one)
}

/// What dive reports for a receipt: `None` for a sample without a
/// violation, else the deciding code and, for a temporal violation, the
/// counterexample's ending kind.
#[derive(Debug, PartialEq)]
enum Expect {
    Sampled,
    Temporal(&'static str),
    Safety(u64),
}

fn deciding(report: &Value) -> Expect {
    if report["result"] == "sampled" {
        return Expect::Sampled;
    }
    let code = report["tlc_code"].as_u64().unwrap_or(0);
    if code != 2116 {
        return Expect::Safety(code);
    }
    let index = report["observed_violation"]["trace"].as_u64().unwrap_or(0);
    let ending = &report["traces"][usize::try_from(index).unwrap_or(0)]["document"]["ending"];
    match ending["kind"].as_str() {
        Some("lasso") => Expect::Temporal("lasso"),
        Some("stuttering") => Expect::Temporal("stuttering"),
        Some("bad-prefix") => Expect::Temporal("bad-prefix"),
        _ => Expect::Temporal("other"),
    }
}

/// Under `--compat=tlc` dive answers each receipt's truth where TLC is
/// sound, and matches its exit status, deciding code, ending kind and, for
/// a deterministic specification, generated count. V1 and Y2 are D-037: dive answers the truth where
/// TLC's view or symmetric loop closure does not. E1 and T5 are D-043: TLC
/// reports `<>[]P` violated on a lasso or a terminal behavior that satisfies it.
#[test]
fn receipts_match_tlc_where_tlc_is_sound() -> Result {
    use Expect::{Safety, Sampled, Temporal};
    let oracle = oracle()?;
    let cases = [
        ("C1", Temporal("lasso")),
        ("C2", Temporal("lasso")),
        ("C3", Temporal("lasso")),
        ("C4", Sampled),
        ("C5", Sampled),
        ("C6", Safety(2110)),
        ("C7", Sampled),
        ("C8", Sampled),
        ("C9", Temporal("stuttering")),
        ("E1", Sampled),
        ("T1", Sampled),
        ("T2", Temporal("stuttering")),
        ("T3", Temporal("stuttering")),
        ("T4", Safety(2114)),
        ("T5", Sampled),
        ("U1", Sampled),
        ("U2", Sampled),
        ("U3", Sampled),
        ("U5", Sampled),
        ("U8", Temporal("stuttering")),
        ("U9", Sampled),
        ("U10", Safety(2114)),
        ("U10d", Sampled),
        ("F1", Temporal("stuttering")),
        ("F2", Sampled),
        ("F3", Sampled),
        ("S1", Temporal("lasso")),
        ("S2", Sampled),
        ("V1", Sampled),
        ("V2", Sampled),
        ("Y1", Sampled),
        ("Y2", Temporal("lasso")),
        ("Y3", Temporal("lasso")),
    ];
    for (id, expected) in cases {
        let receipt = case(&oracle, id)?;
        let (_scratch, file) = fixture(
            receipt["module"].as_str().ok_or("module")?,
            receipt["cfg"].as_str().ok_or("cfg")?,
        )?;
        let report = run(&request(&receipt, file, true)?)?;
        assert_eq!(deciding(&report), expected, "{id}: {report}");
        if ["V1", "Y2", "T5", "E1"].contains(&id) {
            continue;
        }
        assert_eq!(report["exit_code"], receipt["exit"], "{id}: {report}");
        // Fair and Strong choose between actions at random, so only their
        // verdicts are TLC's; the other modules are deterministic.
        let random = ["Fair", "Strong"].contains(&receipt["module"].as_str().unwrap_or_default());
        if matches!(expected, Safety(_)) || random {
            continue;
        }
        assert_eq!(
            report["generated"]
                .as_u64()
                .or(report["statistics"]["generated"].as_u64()),
            receipt["generated"].as_u64(),
            "{id}: {report}"
        );
        if let Temporal(_) = expected {
            assert_eq!(report["violation_validated"], true, "{id}: {report}");
            assert_eq!(
                receipt["stuttering"] == true,
                expected == Temporal("stuttering"),
                "{id}"
            );
        }
    }
    Ok(())
}

/// The false-property set of the reported word is complete, in
/// configuration order (ADR 0126), and the trace classes and per-property
/// counts say what the sample covered.
#[test]
fn a_lasso_names_every_property_false_on_it() -> Result {
    let (_scratch, file) = fixture(
        "Cycle",
        "SPECIFICATION FairSpec\nPROPERTY InfOftenZero EventuallyFive InfOftenFive\n",
    )?;
    let report = run(&{
        let mut built = SimulateRequest::default();
        built.file = file;
        built.seed = Some(1);
        built.traces = 5;
        built.depth = Some(10);
        built
    })?;
    assert_eq!(report["result"], "violation", "{report}");
    assert_eq!(report["observed_violation"]["name"], "EventuallyFive");
    let trace = &report["traces"][0]["document"];
    assert_eq!(
        trace["properties"],
        json!(["EventuallyFive", "InfOftenFive"])
    );
    assert_eq!(trace["closure"], "concrete");
    let properties = &report["statistics"]["properties"];
    assert_eq!(properties[0]["refuted_by_trace"], Value::Null);
    assert_eq!(properties[1]["refuted_by_trace"], 0);
    assert_eq!(properties[2]["refuted_by_trace"], 0);
    assert_eq!(report["statistics"]["trace_classes"]["violated"], 1);
    Ok(())
}

/// C7 and U1 (D-038): a trace cut by the depth under weak fairness has no
/// fair behavior, and the report says so rather than staying silent.
#[test]
fn truncated_traces_are_counted_unchecked() -> Result {
    let oracle = oracle()?;
    for id in ["C7", "U1"] {
        let receipt = case(&oracle, id)?;
        let (_scratch, file) = fixture(
            receipt["module"].as_str().ok_or("module")?,
            receipt["cfg"].as_str().ok_or("cfg")?,
        )?;
        let req = request(&receipt, file, true)?;
        let report = run(&req)?;
        assert_eq!(report["result"], "sampled", "{id}: {report}");
        assert_eq!(report["options"]["liveness_extend"], 0);
        let traces = report["statistics"]["traces_started"].clone();
        let property = &report["statistics"]["properties"][0];
        assert_eq!(property["checked_traces"], 0, "{id}: {report}");
        assert_eq!(property["unchecked_traces"], traces, "{id}: {report}");
        assert_eq!(property["unchecked_reasons"]["truncated"], traces);
        assert_eq!(report["statistics"]["trace_classes"]["truncated"], traces);
        let human = simulate_file(&req)?.render_human();
        assert!(
            human.contains("could not decide it") && human.contains("(not a proof)"),
            "{human}"
        );
    }
    Ok(())
}

/// D-039: in the default profile a trace cut by the depth continues until
/// it closes or terminates. C7's cycle closes after one more step and its
/// violation is found; U1 never closes and stays unchecked. An explicit
/// zero restores TLC's behavior.
#[test]
fn extension_decides_what_the_depth_cut() -> Result {
    let oracle = oracle()?;
    let receipt = case(&oracle, "C7")?;
    let (_scratch, file) = fixture("Cycle", receipt["cfg"].as_str().ok_or("cfg")?)?;
    let report = run(&request(&receipt, file.clone(), false)?)?;
    assert_eq!(report["options"]["liveness_extend"], 2);
    assert_eq!(deciding(&report), Expect::Temporal("lasso"), "{report}");
    assert_eq!(report["violation_validated"], true);
    let off = run(&{
        let mut built = request(&receipt, file, false)?;
        built.liveness_extend = Some(0);
        built
    })?;
    assert_eq!(off["result"], "sampled", "{off}");

    let receipt = case(&oracle, "C8")?;
    let (_scratch, file) = fixture("Cycle", receipt["cfg"].as_str().ok_or("cfg")?)?;
    let report = run(&request(&receipt, file, false)?)?;
    assert_eq!(report["result"], "sampled", "{report}");
    let classes = &report["statistics"]["trace_classes"];
    assert_eq!(classes["extended_closed"], 20, "{report}");
    assert_eq!(report["statistics"]["properties"][0]["checked_traces"], 20);

    let receipt = case(&oracle, "U1")?;
    let (_scratch, file) = fixture("Unbounded", receipt["cfg"].as_str().ok_or("cfg")?)?;
    let report = run(&request(&receipt, file, false)?)?;
    assert_eq!(report["result"], "sampled", "{report}");
    assert_eq!(
        report["statistics"]["properties"][0]["unchecked_reasons"]["truncated"],
        20
    );
    Ok(())
}

/// The default profile's answer for every receipt is its truth where a
/// trace can decide it; truncated traces leave the rest unchecked.
#[test]
fn the_default_profile_answers_the_truth() -> Result {
    let oracle = oracle()?;
    for receipt in oracle["cases"].as_array().into_iter().flatten() {
        let id = receipt["id"].as_str().unwrap_or_default();
        let module = receipt["module"].as_str().unwrap_or_default();
        let cfg = receipt["cfg"].as_str().unwrap_or_default();
        // A deadlock decides before any property (T4, U10).
        if !cfg.contains("PROPERTY")
            || receipt["exit"] == 11
            || ["A", "G"].iter().any(|p| id.starts_with(p))
            || ["U11", "U12", "U13", "U14"].contains(&id)
        {
            continue;
        }
        let (_scratch, file) = fixture(module, cfg)?;
        let report = run(&request(receipt, file, false)?)?;
        let truth = receipt["truth"].as_str().unwrap_or_default();
        match truth {
            "holds" => assert_eq!(report["result"], "sampled", "{id}: {report}"),
            "violated" => {
                // U-cases with `<>` can only be cut by the depth.
                let undecidable = report["result"] == "sampled"
                    && report["statistics"]["properties"]
                        .as_array()
                        .is_none_or(|p| p.iter().all(|p| p["checked_traces"] == 0));
                assert!(
                    report["result"] == "violation" || undecidable,
                    "{id}: {report}"
                );
            }
            _ => {}
        }
    }
    Ok(())
}

/// A finite refutation: under weak fairness no trace of `Unbounded` has a
/// fair behavior, but `(x = 0) => [](x < 4)` is false on every extension
/// of `x = 0 .. 4`. The default profile reports that shortest prefix;
/// `--compat=tlc` does not look for it.
#[test]
fn bad_prefixes_refute_on_truncated_traces() -> Result {
    let source = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../dive-sim/tests/fixtures/temporal/Unbounded.tla"),
    )?;
    let source = source.replace("====", "StartsBounded == (x = 0) => [](x < 4)\n====");
    let (scratch, file) = fixture(
        "Unbounded",
        "SPECIFICATION FairSpec\nPROPERTY StartsBounded\n",
    )?;
    std::fs::write(&file, source)?;
    let mut base = SimulateRequest::default();
    base.file = file;
    base.seed = Some(1);
    base.traces = 5;
    base.depth = Some(10);
    let report = run(&base)?;
    assert_eq!(
        deciding(&report),
        Expect::Temporal("bad-prefix"),
        "{report}"
    );
    assert_eq!(report["violation_validated"], true);
    let document = &report["traces"][0]["document"];
    assert_eq!(document["states"].as_array().map(Vec::len), Some(5));
    assert_eq!(document["version"], 7);
    let tlc = run(&{
        let mut built = base;
        built.compat_tlc = true;
        built
    })?;
    assert_eq!(tlc["result"], "sampled", "{tlc}");
    drop(scratch);
    Ok(())
}

/// A budget stop leaves the property unchecked; it is never a verdict.
#[test]
fn a_budget_stop_is_unchecked() -> Result {
    let (_scratch, file) = fixture("Cycle", "SPECIFICATION FairSpec\nPROPERTY EventuallyFive\n")?;
    let report = run(&{
        let mut built = SimulateRequest::default();
        built.file = file;
        built.seed = Some(1);
        built.traces = 5;
        built.depth = Some(10);
        built.liveness_budget = Some(1);
        built
    })?;
    assert_eq!(report["result"], "sampled", "{report}");
    assert_eq!(report["options"]["liveness_budget"], 1);
    let property = &report["statistics"]["properties"][0];
    assert_eq!(property["unchecked_reasons"]["budget"], 5, "{report}");
    assert_eq!(property["checked_traces"], 0);
    Ok(())
}

/// A counterexample through a step that drew from an unbounded set refuses
/// by name: its word does not carry the drawn members the validator needs.
#[test]
fn a_counterexample_through_drawn_members_refuses() -> Result {
    let directory = std::env::temp_dir().join(format!("dive-sim-s3-drawn-{}", std::process::id()));
    std::fs::create_dir_all(&directory)?;
    let scratch = Scratch(directory.clone());
    let file = directory.join("Drawn.tla");
    std::fs::write(
        &file,
        "---- MODULE Drawn ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == \\E n \\in Nat : x' = n % 3\nSpec == Init /\\ [][Next]_x\n\
         Live == <>(x = 7)\n====\n",
    )?;
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nPROPERTY Live\n",
    )?;
    let report = run(&{
        let mut built = SimulateRequest::default();
        built.file = file;
        built.seed = Some(1);
        built.traces = 20;
        built.depth = Some(10);
        built
    })?;
    assert_eq!(report["result"], "unsupported", "{report}");
    assert!(
        report["message"]
            .as_str()
            .is_some_and(|message| message.contains("members drawn from unbounded sets")),
        "{report}"
    );
    assert_eq!(report["violation_validated"], false);
    assert_eq!(
        report["statistics"]["properties"][0]["refuted_by_trace"],
        Value::Null
    );
    drop(scratch);
    Ok(())
}

/// A configured `Init0 <- RInit` whose target draws makes the start-up
/// effect walk distrust the IR's effect flags. A fairness action that only
/// reads bound variables (`\E i \in S : x' = i`) is still pure, so its
/// property is planned and sampled, and so is one that reads an operator's
/// parameter bound to a pure argument (`\E i \in S : Step(i)`, the
/// `SmokeEWD998` shape). An argument that draws keeps the refusal.
#[test]
fn a_drawing_redirect_admits_fairness_over_bound_variables() -> Result {
    let module = |name: &str, next: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Randomization, TLC\nVARIABLE x\n\
             Init0 == x = 0\nRInit == x \\in RandomSubset(1, {{0, 1}})\n{next}\n\
             Spec == Init0 /\\ [][Next]_x /\\ WF_x(Next)\nProp == []<>(x = 0 \\/ x = 1)\n====\n"
        )
    };
    let cases = [
        ("RedirBound", "Next == \\E i \\in {0, 1} : x' = i", true),
        (
            "RedirCall",
            "Step(n) == x' = n\nNext == \\E i \\in {0, 1} : Step(i)",
            true,
        ),
        (
            "RedirParam",
            "Step(n) == x' = n\nNext == Step(RandomElement({0, 1}))",
            false,
        ),
    ];
    for (name, next, sampled) in cases {
        let directory =
            std::env::temp_dir().join(format!("dive-sim-redirect-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&directory)?;
        let _scratch = Scratch(directory.clone());
        let file = directory.join(format!("{name}.tla"));
        std::fs::write(&file, module(name, next))?;
        std::fs::write(
            file.with_extension("cfg"),
            "CONSTANT Init0 <- RInit\nSPECIFICATION Spec\nPROPERTY Prop\n",
        )?;
        for compat_tlc in [false, true] {
            let mut request = SimulateRequest::default();
            request.file = file.clone();
            request.compat_tlc = compat_tlc;
            request.seed = Some(3);
            request.traces = 5;
            request.depth = Some(6);
            let report = run(&request)?;
            if sampled {
                assert_eq!(report["result"], "sampled", "{name} {compat_tlc}: {report}");
                assert_eq!(report["statistics"]["traces_started"], 5, "{report}");
                // The same seed gives the same traces.
                assert_eq!(run(&request)?["traces"], report["traces"], "{name}");
            } else {
                assert_eq!(
                    report["result"], "unsupported",
                    "{name} {compat_tlc}: {report}"
                );
                assert!(
                    report["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("TLC!RandomElement, which has effects")),
                    "{report}"
                );
            }
        }
    }
    Ok(())
}

/// Under the same drawing redirect, a fairness action that reads an instance
/// declaration runs the substituted expression: a pure one is sampled, and a
/// drawing one keeps the refusal.
#[test]
fn a_drawing_redirect_admits_fairness_over_pure_substitutions() -> Result {
    let cases = [
        ("SubstPure", "{0, 1}", true),
        ("SubstDraw", "{RandomElement({0, 1})}", false),
    ];
    for (name, values, sampled) in cases {
        let directory =
            std::env::temp_dir().join(format!("dive-sim-subst-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&directory)?;
        let _scratch = Scratch(directory.clone());
        std::fs::write(
            directory.join("Inner.tla"),
            "---- MODULE Inner ----\nCONSTANT S\nVARIABLE y\nStep == \\E v \\in S : y' = v\n====\n",
        )?;
        let file = directory.join(format!("{name}.tla"));
        std::fs::write(
            &file,
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, Randomization, TLC\nVARIABLE x\n\
                 Init0 == x = 0\nRInit == x \\in RandomSubset(1, {{0, 1}})\n\
                 I == INSTANCE Inner WITH S <- {values}, y <- x\nNext == I!Step\n\
                 Spec == Init0 /\\ [][Next]_x /\\ WF_x(Next)\nProp == []<>(x = 0 \\/ x = 1)\n====\n"
            ),
        )?;
        std::fs::write(
            file.with_extension("cfg"),
            "CONSTANT Init0 <- RInit\nSPECIFICATION Spec\nPROPERTY Prop\n",
        )?;
        for compat_tlc in [false, true] {
            let mut request = SimulateRequest::default();
            request.file = file.clone();
            request.compat_tlc = compat_tlc;
            request.seed = Some(3);
            request.traces = 5;
            request.depth = Some(6);
            let report = run(&request)?;
            if sampled {
                assert_eq!(report["result"], "sampled", "{name} {compat_tlc}: {report}");
                assert_eq!(report["statistics"]["traces_started"], 5, "{report}");
                assert_eq!(run(&request)?["traces"], report["traces"], "{name}");
            } else {
                assert_eq!(
                    report["result"], "unsupported",
                    "{name} {compat_tlc}: {report}"
                );
                assert!(
                    report["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("unsupported liveness planning")),
                    "{report}"
                );
            }
        }
    }
    Ok(())
}

/// Runs `Spec == Init /\ [][Next]_vars /\ fair` against `Live == property`.
fn sample(
    init: &str,
    next: &str,
    fair: &str,
    property: &str,
    compat_tlc: bool,
    budget: Option<u64>,
) -> Result<Value> {
    let (_scratch, file) = fixture("Cycle", "")?;
    let file = file.with_file_name("Parts.tla");
    std::fs::write(
        &file,
        format!(
            "---- MODULE Parts ----\nEXTENDS Integers, Sequences\nVARIABLES q, n\n\
             Init == {init}\nNext == {next}\n\
             Spec == Init /\\ [][Next]_<<q, n>>{fair}\nLive == {property}\n====\n"
        ),
    )?;
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )?;
    let mut request = SimulateRequest::default();
    request.file = file;
    request.compat_tlc = compat_tlc;
    request.seed = Some(1);
    request.traces = 3;
    request.depth = Some(60);
    request.liveness_budget = budget;
    run(&request)
}

/// A formula under `[]<>`, `<>[]`, `WF` or `SF` that has no value on the
/// trace ends the run, also where the rest decides the property (#2794).
/// TLC's `-simulate` stops with exit 255 on the first six and accepts the
/// last two.
#[test]
fn a_recurring_formula_without_a_value_refuses() -> Result {
    for (property, defined) in [
        ("[]<>(q = <<>>) \\/ []<>(Head(q) = 1)", false),
        ("[]<>(Head(q) = 1) \\/ []<>(q = <<>>)", false),
        ("[]<>(q # <<>>) => []<>(Head(q) = 1)", false),
        ("[]<>(q = <<>>) \\/ <>[][Head(q') = 1]_n", false),
        ("[]<>(q = <<>>) \\/ []<>(ENABLED (n' = Head(q)))", false),
        ("[]<>(q = <<>>) \\/ WF_n(n' = Head(q))", false),
        ("[]<>(q = <<>> \\/ Head(q) = 1)", true),
        ("[]<>(q = <<>>) \\/ []<>(q # <<>> /\\ Head(q) = 1)", true),
    ] {
        for compat_tlc in [false, true] {
            let (init, next) = ("q = <<>> /\\ n = 0", "q' = q /\\ n' = 1 - n");
            let report = sample(init, next, "", property, compat_tlc, None)?;
            if defined {
                assert_eq!(report["result"], "sampled", "{property}: {report}");
            } else {
                assert_eq!(report["result"], "unsupported", "{property}: {report}");
                let message = report["message"].as_str().unwrap_or_default();
                assert!(message.contains("Head"), "{property}: {message}");
            }
        }
    }
    Ok(())
}

/// A formula under a plain `<>`, `[]` or `~>` is read only where the search
/// asks for it, as in TLC, whose `-simulate` gives these results.
#[test]
fn a_formula_that_does_not_recur_is_read_where_it_is_asked_for() -> Result {
    let queue = ("q = <<>> /\\ n = 0", "q' = q /\\ n' = 1 - n");
    for property in [
        "(q # <<>>) ~> (Head(q) = 1)",
        "[]((q # <<>>) => <>(Head(q) = 1))",
    ] {
        let report = sample(queue.0, queue.1, "", property, true, None)?;
        assert_eq!(report["result"], "sampled", "{property}: {report}");
    }
    for compat_tlc in [false, true] {
        let report = sample(
            "q = <<>> /\\ n = 0",
            "n < 2 /\\ n' = n + 1 /\\ q' = q",
            "",
            "<>(1 \\div (2 - n) = 1)",
            compat_tlc,
            None,
        )?;
        assert_eq!(report["result"], "violation", "{report}");
    }
    Ok(())
}

/// TLC reads a predicate under a property's `<>[]` on the first state and
/// where a step reaches a new state, so not on 1, which leads back to 0. The
/// other forms are read there too. TLC's `-simulate` gives 0 and 255.
#[test]
fn a_predicate_that_closes_the_loop_is_read_as_tlc_does() -> Result {
    for (property, result) in [
        ("<>[](1 \\div (n - 1) < 7)", "sampled"),
        ("<>[](1 \\div n < 7)", "unsupported"),
        ("[]<>(1 \\div (n - 1) < 7)", "unsupported"),
        ("<>[][1 \\div (n - 1) < 7]_n", "unsupported"),
    ] {
        let report = sample(
            "q = <<>> /\\ n = 0",
            "n' = 1 - n /\\ q' = q",
            "",
            &format!("[]<>(n >= 0) \\/ ({property})"),
            true,
            None,
        )?;
        assert_eq!(report["result"], result, "{property}: {report}");
    }
    Ok(())
}

/// Reading the recurring formulas stops at the budget and leaves the trace
/// unchecked. A violation the search found is reported without it.
#[test]
fn reading_the_recurring_formulas_keeps_the_budget() -> Result {
    let model = |property, budget| {
        sample(
            "q = <<>> /\\ n = 0",
            "n' = (n + 1) % 50 /\\ q' = q",
            " /\\ WF_n(n' = (n + 1) % 50)",
            property,
            true,
            budget,
        )
    };
    // 50 states with an ENABLED each cost 800 units to read.
    let report = model("<>(n = 99)", Some(600))?;
    assert_eq!(report["result"], "violation", "{report}");
    for (budget, unchecked) in [(Some(600), 3), (None, 0)] {
        let report = model("<>(n = 1)", budget)?;
        assert_eq!(report["result"], "sampled", "{report}");
        let property = &report["statistics"]["properties"][0];
        assert_eq!(
            property["unchecked_reasons"]["budget"]
                .as_u64()
                .unwrap_or(0),
            unchecked,
            "{report}"
        );
    }
    Ok(())
}
