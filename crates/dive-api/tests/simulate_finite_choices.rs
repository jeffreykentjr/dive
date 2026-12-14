//! File simulation retains independent validity for executed native choices.
#![allow(clippy::expect_used, reason = "fixture setup and exact report checks")]
#[path = "support/refused.rs"]
mod refused;

use dive_api::{SimulateRequest, simulate_file};

#[test]
fn native_random_steps_and_startup_have_reproducible_validated_samples() {
    let root = std::env::temp_dir().join(format!("dive-finite-choices-{}", std::process::id()));
    std::fs::create_dir_all(&root).expect("fixture directory");
    let file = root.join("Choices.tla");
    std::fs::write(&file,"---- MODULE Choices ----\nEXTENDS Naturals,TLC\nCONSTANT C\nVARIABLE x\nPick==RandomElement({0,1})\nInit==x=C\nNext==x'=RandomElement(1..1000000)\n====\n").expect("source");
    std::fs::write(
        file.with_extension("cfg"),
        "CONSTANT C <- Pick\nINIT Init\nNEXT Next\n",
    )
    .expect("configuration");
    for compat_tlc in [false, true] {
        let mut request = SimulateRequest::default();
        file.clone_into(&mut request.file);
        request.compat_tlc = compat_tlc;
        request.seed = Some(7);
        request.depth = Some(100);
        request.traces = 2;
        // ADR 0162 §8: each step draws from its own trace position, and
        // the document records it. A configured `C <- Pick` names Pick's
        // body, which TLC evaluates at every use (fixture `random-ops`, C3),
        // so Init draws too; start-up's own evaluation of Pick is recorded
        // as a start-up draw.
        let first = simulate_file(&request).expect("simulation").to_json();
        let again = simulate_file(&request).expect("simulation").to_json();
        assert_eq!(
            first["traces"], again["traces"],
            "a seed reproduces its samples"
        );
        assert_eq!(first["result"], "sampled", "{first}");
        for trace in first["traces"].as_array().expect("traces") {
            assert_eq!(trace["validation"]["result"], "valid", "{trace}");
            let document = &trace["document"];
            let states = document["states"].as_array().expect("states");
            assert_eq!(states.len(), 101);
            let picked = &document["startup_draws"][0];
            assert!(*picked == 0 || *picked == 1, "{document}");
            let initial = &states[0]["values"]["x"];
            assert!(*initial == 0 || *initial == 1, "{document}");
            assert_eq!(states[0]["draws"], serde_json::json!([initial]));
            for state in &states[1..] {
                assert_eq!(state["draws"], serde_json::json!([state["values"]["x"]]));
            }
        }
    }
    check_action_contexts(&file);
    std::fs::write(&file,"---- MODULE Choices ----\nEXTENDS TLC\nVARIABLE x\nInit==x=TLCGet(\"config\").seed\nNext==UNCHANGED x\n====\n").expect("configuration source");
    std::fs::write(file.with_extension("cfg"), "INIT Init\nNEXT Next\n")
        .expect("configuration fixture");
    for compat_tlc in [false, true] {
        let report = simulate_file(&{
            let mut built = SimulateRequest::default();
            file.clone_into(&mut built.file);
            built.compat_tlc = compat_tlc;
            built.seed = Some(7);
            built.depth = Some(2);
            built.traces = 1;
            built
        })
        .expect("actual runtime config");
        // `TLCGet("config")` is the run's record, here its seed (D-057).
        let json = report.to_json();
        assert_eq!(json["result"], "sampled", "{json}");
        assert_eq!(report.exit_code(), 0, "{json}");
        for trace in json["traces"].as_array().into_iter().flatten() {
            assert_eq!(trace["validation"]["result"], "valid", "{json}");
            // TLC's record holds the seed as a string.
            let x = &trace["document"]["states"][0]["values"]["x"];
            assert!(x == "7" || x.to_string().contains("\"7\""), "{json}");
        }
    }
    std::fs::remove_dir_all(root).expect("fixture cleanup");
}

fn check_action_contexts(file: &std::path::Path) {
    let contexts: serde_json::Value = serde_json::from_str(include_str!(
        "../../dive-sim/tests/fixtures/finite-choices/oracle.json"
    ))
    .expect("primary context contracts");
    assert_eq!(contexts["oracle"], "tlc-2026.10.06.014338");
    for (case, source) in [
        (
            "let-action",
            include_str!("../../dive-sim/tests/fixtures/finite-choices/let-action/Choices.tla"),
        ),
        (
            "bound-action",
            include_str!("../../dive-sim/tests/fixtures/finite-choices/bound-action/Choices.tla"),
        ),
    ] {
        let expected = contexts["cases"]
            .as_array()
            .expect("primary cases")
            .iter()
            .find(|row| row["case"] == case)
            .expect("case contract");
        assert_eq!(expected["physical_exit"], 0);
        std::fs::write(file, source).expect("captured action");
        let config = if case == "let-action" {
            include_str!("../../dive-sim/tests/fixtures/finite-choices/let-action/Choices.cfg")
        } else {
            include_str!("../../dive-sim/tests/fixtures/finite-choices/bound-action/Choices.cfg")
        };
        std::fs::write(file.with_extension("cfg"), config).expect("action configuration");
        if case == "let-action" {
            // Only the retired reference engine sampled this LET-bound draw
            // (#791, #910); Core refuses it by name.
            for compat_tlc in [false, true] {
                let report = simulate_file(&{
                    let mut built = SimulateRequest::default();
                    built.file = file.to_path_buf();
                    built.compat_tlc = compat_tlc;
                    built.seed = Some(7);
                    built.depth = Some(4);
                    built.traces = 2;
                    built
                })
                .expect("captured Next");
                refused::assert_refused(
                    &report.to_json(),
                    report.exit_code(),
                    refused::EFFECT_REUSED_IN_CONJUNCTS,
                );
            }
            continue;
        }
        for compat_tlc in [false, true] {
            let report = simulate_file(&{
                let mut built = SimulateRequest::default();
                built.file = file.to_path_buf();
                built.compat_tlc = compat_tlc;
                built.seed = Some(7);
                built.depth = Some(4);
                built.traces = 2;
                built
            })
            .expect("captured Next")
            .to_json();
            assert_eq!(report["result"], "sampled", "{case}: {report}");
            let traces = report["traces"].as_array().expect("captured samples");
            assert!(
                traces
                    .iter()
                    .all(|trace| trace["validation"]["result"] == "valid")
            );
            if expected["some_successors_differ_within_row"] == true {
                assert!(
                    traces.iter().any(|trace| trace["document"]["states"]
                        .as_array()
                        .expect("states")
                        .iter()
                        .skip(1)
                        .any(|row| row["values"]["a"] != row["values"]["b"])),
                    "uncached LET action context: {case}: {report}"
                );
            } else {
                // getActions freezes constant arguments once during binding;
                // every reached row retains that same actual capture.
                let captured = traces[0]["document"]["states"][1]["values"]["a"].clone();
                assert!(
                    traces.iter().all(|trace| trace["document"]["states"]
                        .as_array()
                        .expect("states")
                        .iter()
                        .skip(1)
                        .all(
                            |row| row["values"]["a"] == captured && row["values"]["b"] == captured
                        )),
                    "constant action argument: {report}"
                );
            }
        }
    }
}
