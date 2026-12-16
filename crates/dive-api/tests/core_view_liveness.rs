//! Temporal properties under a `VIEW` on Core (issue #1695): checked on the
//! quotient when every class is certified, otherwise on the concrete graph
//! when it finishes within the budget, and refused by name when it does not.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;
use std::time::{Duration, Instant};

use dive_api::{BudgetSetting, CheckRequest, check_file};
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

fn spec(tag: &str, module: &str, cfg: &str) -> Spec {
    let dir = std::env::temp_dir().join(format!("dive-view-liveness-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("ViewLive.tla");
    std::fs::write(&file, module).expect("module");
    std::fs::write(dir.join("ViewLive.cfg"), cfg).expect("cfg");
    Spec { dir, file }
}

fn run(s: &Spec, compat_tlc: bool, workers: usize) -> Value {
    let req = CheckRequest {
        config: Some(s.file.with_extension("cfg")),
        file: s.file.clone(),
        compat_tlc,
        workers: Some(workers),
        seed: Some(0),
        ..CheckRequest::default()
    };
    check_file(&req).expect("check runs").to_json()
}

const MODULE: &str = "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = h + 1
Copy == x' = h /\\ h' = 1 - h
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
CopySpec == x = 0 /\\ h = 1 /\\ [][Copy]_vars
View == x
Toggles == []<>(x = 1)
Never == []<>(x = 2)
Grows == <>(h > 3)
====
";

#[test]
fn a_property_of_the_kept_data_holds_on_the_certified_quotient() {
    // The concrete graph is infinite (h grows); the quotient has two classes.
    let s = spec(
        "holds",
        MODULE,
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Toggles\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "success", "{d}");
            assert_eq!(d["statistics"]["distinct"], 2, "{d}");
        }
    }
}

#[test]
fn a_property_of_dropped_data_on_an_unbounded_concrete_graph_is_refused_by_name() {
    // The quotient is not certified, and the concrete graph (h grows) does
    // not finish within the state bound.
    let s = spec(
        "dropped",
        MODULE,
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Grows\n",
    );
    for compat_tlc in [false, true] {
        let req = CheckRequest {
            config: Some(s.file.with_extension("cfg")),
            file: s.file.clone(),
            compat_tlc,
            workers: Some(1),
            seed: Some(0),
            max_states: Some(1000),
            ..CheckRequest::default()
        };
        let d = check_file(&req).expect("check runs").to_json();
        let message = d["message"].as_str().unwrap_or_default();
        assert_eq!(d["verdict"], "unsupported", "{d}");
        assert!(message.contains("reads data the VIEW drops"), "{d}");
        assert!(
            message.ends_with(
                "; the concrete graph did not finish within the run's budget or 1000 states"
            ),
            "{d}"
        );
        assert!(d["view_liveness"].is_null(), "{d}");
    }
}

/// Validates `d`'s counterexample independently, against the configuration
/// with its `VIEW`.
fn assert_validated(file: &std::path::Path, cfg: &std::path::Path, compat_tlc: bool, d: &Value) {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    assert_eq!(d["counterexample"]["trace"]["closure"], "concrete", "{d}");
    let trace = TraceDoc::from_json(&d["counterexample"]["trace"]).expect("trace document");
    let model = SpecModel::load(
        file,
        cfg,
        &TraceOptions {
            compat_tlc,
            ..TraceOptions::default()
        },
    )
    .expect("independent model");
    assert_eq!(
        model.try_validate(&trace).expect("validation").validation,
        Validation::Valid,
        "{d}"
    );
}

#[test]
fn copying_dropped_data_into_kept_data_is_checked_on_the_concrete_graph() {
    // `x' = h` copies dropped data, so the quotient is not certified. On the
    // concrete graph's two states CopySpec may stutter forever, so Toggles
    // is violated.
    let s = spec(
        "copied",
        MODULE,
        "SPECIFICATION CopySpec\nVIEW View\nPROPERTY Toggles\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "liveness-violation", "{d}");
            assert_eq!(d["property"], "Toggles", "{d}");
            assert_eq!(d["statistics"]["distinct"], 2, "{d}");
            assert_eq!(d["view_liveness"]["effective"], "concrete", "{d}");
            let reason = d["view_liveness"]["uncertified"]
                .as_str()
                .unwrap_or_default();
            assert!(reason.contains("copies data the VIEW drops"), "{d}");
            assert_validated(&s.file, &s.file.with_extension("cfg"), compat_tlc, &d);
        }
    }
}

#[test]
fn a_violation_on_the_certified_quotient_closes_on_the_view() {
    // x toggles while h counts up: the loop between the two classes closes
    // on a state with x = 0 and h = 2, which has the VIEW of the first.
    let s = spec(
        "violated",
        MODULE,
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Never\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "liveness-violation", "{}", d["message"]);
            assert_eq!(d["statistics"]["distinct"], 2, "{d}");
            let trace = &d["counterexample"]["trace"];
            assert_eq!(trace["closure"], "view", "{trace}");
            assert_eq!(trace["length"], 2, "{trace}");
            assert_eq!(trace["states"].as_array().map(Vec::len), Some(3), "{trace}");
            assert_eq!(trace["properties"], serde_json::json!(["Never"]), "{trace}");
            // The harness's fresh trace binding validates it too.
            let opts = dive_api::trace::TraceOptions {
                compat_tlc,
                run: Some((0, 0)),
                ..dive_api::trace::TraceOptions::default()
            };
            let spec =
                dive_api::trace::SpecModel::load(&s.file, &s.file.with_extension("cfg"), &opts)
                    .expect("binds");
            let doc = dive_api::trace::TraceDoc::from_json(trace).expect("reads");
            let report = spec.validate(&doc);
            assert_eq!(
                report.validation,
                dive_api::trace::Validation::Valid,
                "{report:?}"
            );
        }
    }
}

/// Two steps from the class `x = 1` into the class `x = 0` differ on the
/// strong-fairness action `A`: only the one setting `y` to 1 is an `A` step.
/// Each edge keeps its own step's truth, whatever order generates them.
const TWINS: &str = "---- MODULE ViewLive ----
EXTENDS Integers
CONSTANT Reverse
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
Jump(v) == x' = 1 - x /\\ y' = v
Next == IF Reverse THEN Jump(1) \\/ Jump(0) ELSE Jump(0) \\/ Jump(1)
A == x = 1 /\\ Jump(1)
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next) /\\ SF_vars(A)
View == x
Toggles == []<>(x = 1)
TakesA == []<><<A>>_vars
Never == []<>(x = 9)
====
";

#[test]
fn steps_into_one_class_that_differ_on_a_temporal_action_keep_their_own_truth() {
    for reverse in ["FALSE", "TRUE"] {
        for (property, holds) in [("Toggles", true), ("TakesA", true), ("Never", false)] {
            let s = spec(
                &format!("twins-{reverse}-{property}"),
                TWINS,
                &format!(
                    "CONSTANT Reverse = {reverse}\nSPECIFICATION Spec\nVIEW View\nPROPERTY {property}\n"
                ),
            );
            for compat_tlc in [false, true] {
                for workers in [1, 4] {
                    let d = run(&s, compat_tlc, workers);
                    let at = format!("{reverse}/{property}/{compat_tlc}/W{workers}: {d}");
                    if holds {
                        assert_eq!(d["verdict"], "success", "{at}");
                        assert_eq!(d["statistics"]["distinct"], 2, "{at}");
                    } else {
                        // A fair behavior takes A infinitely often, in
                        // either order: its counterexample takes the A step
                        // into x = 0, whichever step represents the class.
                        assert_eq!(d["verdict"], "liveness-violation", "{at}");
                        assert_eq!(d["property"], property, "{at}");
                        assert_eq!(d["statistics"]["distinct"], 2, "{at}");
                        let trace = &d["counterexample"]["trace"];
                        let ys: Vec<_> = trace["states"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .map(|state| state["values"]["y"].clone())
                            .collect();
                        assert!(ys.contains(&serde_json::json!(1)), "{at}");
                        let opts = dive_api::trace::TraceOptions {
                            compat_tlc,
                            ..dive_api::trace::TraceOptions::default()
                        };
                        let model = dive_api::trace::SpecModel::load(
                            &s.file,
                            &s.file.with_extension("cfg"),
                            &opts,
                        )
                        .expect("binds");
                        let doc = dive_api::trace::TraceDoc::from_json(trace).expect("reads");
                        assert_eq!(
                            model.validate(&doc).validation,
                            dive_api::trace::Validation::Valid,
                            "{at}"
                        );
                    }
                }
            }
        }
    }
}

/// The controls of `conformance/corpus/view-liveness-certificate`: each
/// `Unsound.cfg` keeps a VIEW under which TLC's quotient answer is wrong, and
/// its `Sound.cfg` twin drops only `w`, which nothing reads.
fn control_dir(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/view-liveness-certificate/specifications")
        .join(name)
}

fn control(name: &str, cfg: &str, compat_tlc: bool, workers: usize) -> Value {
    let dir = control_dir(name);
    let req = CheckRequest {
        config: Some(dir.join(format!("{cfg}.cfg"))),
        file: dir.join(format!("{name}.tla")),
        compat_tlc,
        workers: Some(workers),
        seed: Some(0),
        ..CheckRequest::default()
    };
    check_file(&req).expect("check runs").to_json()
}

/// Each control's uncertified reason, its truth on the concrete graph and
/// that graph's distinct states (`None` for a violation, whose counts are
/// the counterexample's search).
const CONTROLS: [(&str, &str, Option<u64>, u64); 5] = [
    ("AtomReadsDropped", "reads data the VIEW drops", Some(4), 4),
    ("EnabledReadsDropped", "reads data the VIEW drops", None, 4),
    ("GuardReadsDropped", "reads data the VIEW drops", Some(4), 4),
    (
        "SuccessorDepends",
        "into a part of `x` the VIEW keeps",
        None,
        4,
    ),
    (
        "CounterSomeMembers",
        "into a part of `x` the VIEW keeps",
        Some(9),
        9,
    ),
];

#[test]
fn an_unsound_view_is_checked_on_the_concrete_graph() {
    for (name, reason, holds, _) in CONTROLS {
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let d = control(name, "Unsound", compat_tlc, workers);
                let at = format!("{name}/{compat_tlc}/W{workers}: {d}");
                assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}");
                let uncertified = d["view_liveness"]["uncertified"]
                    .as_str()
                    .unwrap_or_default();
                assert!(uncertified.contains(reason), "{at}");
                if let Some(distinct) = holds {
                    assert_eq!(d["verdict"], "success", "{at}");
                    assert_eq!(d["statistics"]["distinct"], distinct, "{at}");
                } else {
                    assert_eq!(d["verdict"], "liveness-violation", "{at}");
                    assert_eq!(d["property"], "Prop", "{at}");
                    let dir = control_dir(name);
                    assert_validated(
                        &dir.join(format!("{name}.tla")),
                        &dir.join("Unsound.cfg"),
                        compat_tlc,
                        &d,
                    );
                }
            }
        }
    }
}

#[test]
fn the_sound_twin_of_each_control_is_checked_on_its_quotient() {
    for (name, _, _, distinct) in CONTROLS {
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let d = control(name, "Sound", compat_tlc, workers);
                assert_eq!(d["verdict"], "success", "{name}: {}", d["message"]);
                assert_eq!(d["statistics"]["distinct"], distinct, "{name}");
            }
        }
    }
}

/// `ActionReadsDropped`: the action property `[][c' # 0]_vars` reads `c`,
/// which `DropC` drops. The search under the VIEW never takes the step out
/// of `c = 2`, so its success is not proved, and the property is checked on
/// the concrete graph, where that step violates it.
#[test]
fn an_action_property_of_dropped_data_is_checked_on_the_concrete_graph() {
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = control("ActionReadsDropped", "Unsound", compat_tlc, workers);
            let at = format!("{compat_tlc}/W{workers}: {d}");
            assert_eq!(d["verdict"], "action-property-violation", "{at}");
            assert_eq!(d["property"], "Prop", "{at}");
            assert_eq!(d["statistics"]["distinct"], 4, "{at}");
            assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}");
            let reason = d["view_liveness"]["uncertified"]
                .as_str()
                .unwrap_or_default();
            assert!(reason.contains("reads data the VIEW drops"), "{at}");
            let dir = control_dir("ActionReadsDropped");
            assert_validated(
                &dir.join("ActionReadsDropped.tla"),
                &dir.join("Unsound.cfg"),
                compat_tlc,
                &d,
            );
        }
    }
}

/// A violation of an action property found under the VIEW is a step of a
/// reachable state, so it stands with the search's counts.
#[test]
fn an_action_property_violated_under_the_view_keeps_the_violation() {
    let s = spec(
        "action-kept",
        "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
Spec == Init /\\ [][Next]_vars
Prop == [][h' # 2]_vars
View == x
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Prop\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "action-property-violation", "{d}");
            assert_eq!(d["statistics"]["distinct"], 2, "{d}");
            assert!(d["view_liveness"].is_null(), "{d}");
        }
    }
}

/// An action property that reads only data the VIEW keeps is certified on
/// the quotient: its success stands with TLC's counts, although the
/// concrete graph (`h` grows) is unbounded.
#[test]
fn an_action_property_of_kept_data_holds_on_the_certified_quotient() {
    let s = spec(
        "action-kept-data",
        &MODULE.replace("====", "Kept == [][x' # x]_vars\n===="),
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Kept\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "success", "{d}");
            assert_eq!(d["statistics"]["distinct"], 2, "{d}");
            assert!(d["view_liveness"].is_null(), "{d}");
        }
    }
}

/// An action property that reads data the VIEW drops is not certified, so
/// its success under the VIEW is checked on the concrete graph, which finds
/// the step to `h = 3` the search under the VIEW never takes.
#[test]
fn an_action_property_of_dropped_data_falls_back_to_the_concrete_graph() {
    let s = spec(
        "action-dropped-data",
        &MODULE.replace("====", "NotThree == [][h' # 3]_vars\n===="),
        "SPECIFICATION Spec\nVIEW View\nPROPERTY NotThree\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "action-property-violation", "{d}");
            assert_eq!(d["property"], "NotThree", "{d}");
            assert_eq!(d["view_liveness"]["effective"], "concrete", "{d}");
            let reason = d["view_liveness"]["uncertified"]
                .as_str()
                .unwrap_or_default();
            assert!(reason.contains("reads data the VIEW drops"), "{d}");
            assert_validated(&s.file, &s.file.with_extension("cfg"), compat_tlc, &d);
        }
    }
}

/// `InvariantReadsDropped` and `BoxReadsDropped`: an invariant and a `[]P`
/// property that read `c`, which `DropC` drops. The search under the VIEW
/// never keeps the state with `c = 2`, so its success is not proved, and the
/// check runs on the concrete graph, where that state violates them.
#[test]
fn an_invariant_of_dropped_data_is_checked_on_the_concrete_graph() {
    for (name, property) in [
        ("InvariantReadsDropped", "Inv"),
        ("BoxReadsDropped", "Prop"),
    ] {
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let d = control(name, "Unsound", compat_tlc, workers);
                let at = format!("{name}/{compat_tlc}/W{workers}: {d}");
                assert_eq!(d["verdict"], "invariant-violation", "{at}");
                assert_eq!(d["property"], property, "{at}");
                assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}");
                let reason = d["view_liveness"]["uncertified"]
                    .as_str()
                    .unwrap_or_default();
                assert!(reason.contains("reads data the VIEW drops"), "{at}");
                let dir = control_dir(name);
                assert_validated(
                    &dir.join(format!("{name}.tla")),
                    &dir.join("Unsound.cfg"),
                    compat_tlc,
                    &d,
                );
            }
        }
    }
}

/// An invariant that reads only data the VIEW keeps is certified on the
/// quotient, with TLC's counts, although the concrete graph (`h` grows) is
/// unbounded.
#[test]
fn an_invariant_of_kept_data_holds_on_the_certified_quotient() {
    let s = spec(
        "invariant-kept-data",
        &MODULE.replace("====", "Bit == x \\in {0, 1}\n===="),
        "SPECIFICATION Spec\nVIEW View\nINVARIANT Bit\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "success", "{d}");
            assert_eq!(d["statistics"]["distinct"], 2, "{d}");
            assert!(d["view_liveness"].is_null(), "{d}");
        }
    }
}

/// With a temporal property as well, the liveness route certifies the
/// quotient for the invariant too: one that reads dropped data sends the
/// whole check to the concrete graph.
#[test]
fn an_invariant_of_dropped_data_beside_a_temporal_property_uses_the_concrete_graph() {
    let s = spec(
        "invariant-temporal",
        "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLES x, c
vars == <<x, c>>
Init == x = 0 /\\ c = 0
Next == x' = 1 - x /\\ c' = (c + 1) % 3
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Toggles == []<>(x = 1)
Inv == c # 2
View == x
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Toggles\nINVARIANT Inv\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "invariant-violation", "{d}");
            assert_eq!(d["property"], "Inv", "{d}");
            assert_eq!(d["view_liveness"]["effective"], "concrete", "{d}");
            assert_validated(&s.file, &s.file.with_extension("cfg"), compat_tlc, &d);
        }
    }
}

/// Each step to `x = 1` leaves the model, through an `ACTION_CONSTRAINT`
/// or a `CONSTRAINT`. Core checks an action property on every generated
/// step, so the step from `h = 1` violates `Prop`; it reads `h`, which the
/// VIEW drops, so the certificate must decide `Prop` on steps that leave the
/// model too, and the run falls back to the concrete graph: on the safety
/// route alone, and on the liveness route beside `Live`.
const OUT_OF_MODEL: &str = "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h \\in {0, 1}
Next == x < 3 /\\ x' = x + 1 /\\ h' = h
Spec == Init /\\ [][Next]_vars
Prop == [][x' # x => h = 0]_vars
View == x
AC == x' < 1
SC == x < 1
Live == <>(x >= 0)
====
";

#[test]
fn an_action_property_on_a_step_leaving_the_model_is_certified_or_checked_concretely() {
    for (tag, constraint) in [
        ("out-action", "ACTION_CONSTRAINT AC"),
        ("out-state", "CONSTRAINT SC"),
    ] {
        for (suffix, live) in [("", ""), ("-live", "PROPERTY Live\n")] {
            let s = spec(
                &format!("{tag}{suffix}"),
                OUT_OF_MODEL,
                &format!("SPECIFICATION Spec\n{constraint}\nVIEW View\nPROPERTY Prop\n{live}"),
            );
            for compat_tlc in [false, true] {
                for workers in [1, 4] {
                    let d = run(&s, compat_tlc, workers);
                    let at = format!("{tag}{suffix} {compat_tlc}/W{workers}: {d}");
                    assert_eq!(d["verdict"], "action-property-violation", "{at}");
                    assert_eq!(d["property"], "Prop", "{at}");
                    assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}");
                    assert_validated(&s.file, &s.file.with_extension("cfg"), compat_tlc, &d);
                }
            }
        }
    }
}

/// The same steps leaving the model, with a property of the kept data only:
/// decided on every step, it is certified, and its success stands with the
/// search's counts.
#[test]
fn an_action_property_of_kept_data_on_a_step_leaving_the_model_is_certified() {
    let s = spec(
        "out-kept",
        &OUT_OF_MODEL.replace("====", "Up == [][x' # x => x' = x + 1]_vars\n===="),
        "SPECIFICATION Spec\nACTION_CONSTRAINT AC\nVIEW View\nPROPERTY Up\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "success", "{d}");
            assert_eq!(d["statistics"]["distinct"], 1, "{d}");
            assert!(d["view_liveness"].is_null(), "{d}");
        }
    }
}

/// Core checks the invariants on every generated state, also on one
/// outside the model, so `InvOut` fails at `x = 1` from `h = 1` although
/// the constraint excludes that state. It reads `h`, which the VIEW drops,
/// so the run falls back to the concrete graph, on the safety route alone
/// and beside a temporal property of the kept data.
#[test]
fn an_invariant_on_a_state_leaving_the_model_is_certified_or_checked_concretely() {
    let module = OUT_OF_MODEL.replace("====", "InvOut == x > 0 => h = 0\nEv == <>(x = 0)\n====");
    for (tag, constraint) in [
        ("inv-out-action", "ACTION_CONSTRAINT AC"),
        ("inv-out-state", "CONSTRAINT SC"),
    ] {
        for (suffix, property) in [("", ""), ("-temporal", "PROPERTY Ev\n")] {
            let s = spec(
                &format!("{tag}{suffix}"),
                &module,
                &format!(
                    "SPECIFICATION Spec\n{constraint}\nVIEW View\nINVARIANT InvOut\n{property}"
                ),
            );
            for compat_tlc in [false, true] {
                for workers in [1, 4] {
                    let d = run(&s, compat_tlc, workers);
                    let at = format!("{tag}{suffix} {compat_tlc}/W{workers}: {d}");
                    assert_eq!(d["verdict"], "invariant-violation", "{at}");
                    assert_eq!(d["property"], "InvOut", "{at}");
                    assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}");
                    assert_validated(&s.file, &s.file.with_extension("cfg"), compat_tlc, &d);
                }
            }
        }
    }
}

/// The checks the search makes outside the steps between kept states, each
/// reading `h`, which `View` drops: its invariants and `[]P` on states that
/// leave the model, a `PROPERTY`'s initial predicate on every initial state,
/// and deadlock on every state. Under the VIEW each must give the result of
/// the run without it, alone and beside a temporal property.
const SAFETY_EDGES: &str = "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h \\in {0, 1}
Next == x < 3 /\\ x' = x + 1 /\\ h' = h
Spec == Init /\\ [][Next]_vars
Dl == x' = 1 - x /\\ h' = h /\\ h = 0
DlSpec == Init /\\ [][Dl]_vars
View == x
AC == x' < 1
SC == x < 1
C2 == x < 2
Inv == x < 1 \\/ h = 0
InvIf == IF x < 1 THEN TRUE ELSE h = 0
Inv2 == ~(x = 2 /\\ h = 1)
BoxP == [](x < 1 \\/ h = 0)
P0 == h = 0
Live == <>(x >= 0)
====
";

/// Each case: a name and its configuration without the VIEW.
const SAFETY_EDGE_CASES: [(&str, &str); 8] = [
    (
        "inv-state",
        "SPECIFICATION Spec\nCONSTRAINT SC\nINVARIANT Inv\n",
    ),
    (
        "inv-action",
        "SPECIFICATION Spec\nACTION_CONSTRAINT AC\nINVARIANT Inv\n",
    ),
    (
        "inv-if",
        "SPECIFICATION Spec\nCONSTRAINT SC\nINVARIANT InvIf\n",
    ),
    (
        "inv-c2",
        "SPECIFICATION Spec\nCONSTRAINT C2\nINVARIANT Inv2\n",
    ),
    ("box", "SPECIFICATION Spec\nCONSTRAINT SC\nPROPERTY BoxP\n"),
    (
        "init",
        "SPECIFICATION Spec\nPROPERTY P0\nCHECK_DEADLOCK FALSE\n",
    ),
    ("deadlock", "SPECIFICATION DlSpec\n"),
    ("deadlock-true", "SPECIFICATION DlSpec\nINVARIANT TRUE\n"),
];

#[test]
fn checks_outside_the_kept_steps_are_certified_or_checked_concretely() {
    for (name, cfg) in SAFETY_EDGE_CASES {
        for (suffix, live) in [("", ""), ("-live", "PROPERTY Live\n")] {
            let tag = format!("edge-{name}{suffix}");
            let plain = spec(
                &format!("{tag}-plain"),
                SAFETY_EDGES,
                &format!("{cfg}{live}"),
            );
            let viewed = spec(&tag, SAFETY_EDGES, &format!("{cfg}{live}VIEW View\n"));
            for compat_tlc in [false, true] {
                for workers in [1, 4] {
                    let at = format!("{tag} {compat_tlc}/W{workers}");
                    let want = run(&plain, compat_tlc, workers);
                    assert_ne!(want["verdict"], "success", "{at}: {want}");
                    let d = run(&viewed, compat_tlc, workers);
                    assert_eq!(d["verdict"], want["verdict"], "{at}: {d}");
                    assert_eq!(d["property"], want["property"], "{at}: {d}");
                    assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}: {d}");
                    assert_validated(
                        &viewed.file,
                        &viewed.file.with_extension("cfg"),
                        compat_tlc,
                        &d,
                    );
                }
            }
        }
    }
}

/// Errors that only a merged state raises: `h` is 1 in the kept state and
/// 5 in the merged one, where `1 \div (h - 5)` divides by zero. The VIEW
/// certificate does not compute a partial operator on dropped data, and a
/// junction does not drop an undecided operand that may fail before the
/// deciding one, so each run checks the graph without the VIEW and reports
/// the error.
const HIDDEN_ERRORS: &str = "---- MODULE ViewLive ----
EXTENDS Naturals, Sequences
VARIABLES x, h
View == x
Init == x = 0 /\\ h = 1
Next == x = 0 /\\ x' = 1 /\\ h' \\in {1, 5}
NextErr == \\/ x = 0 /\\ x' = 1 /\\ h' \\in {1, 5}
           \\/ x = 1 /\\ x' = 2 /\\ h' = h /\\ <<1 \\div (h - 5)>> # <<>>
           \\/ x = 2 /\\ x' = 2 /\\ h' = h
InitLet == x = 0 /\\ (h = 1 \\/ h = 0)
NextLet == x' = 1 - x /\\ h' = h
ErrLen == Len(<<1 \\div (h - 5)>>) = 1
InvLet == LET y == x \\div h IN y = y
Pend == (h = 5 => 1 \\div (h - 5) = 0) \\/ x >= 0
InitS == x = 0 /\\ h = \"a\"
NextS == x = 0 /\\ x' = 1 /\\ h' \\in {\"a\", \"b\"}
StrPlus == (IF h = \"b\" THEN h + 1 = 0 ELSE TRUE) \\/ x >= 0
NextK == x = 0 /\\ x' = 1 /\\ (h' = 1 \\/ h' = \"a\")
MixEq == h # 2 \\/ x >= 0
MixOpen == h # 2 \\/ x < 0
F == [i \\in {1} |-> 0]
ApplyOut == F[h] = F[h]
Op(a, b) == a \\/ b
OpTwice == Op(Op(h = 1, 1 \\div (x - x) = 0), x >= 0)
LetTwice == LET J(a, b) == a \\/ b IN J(J(h = 1, 1 \\div (x - x) = 0), x >= 0)
RECURSIVE RecOr(_)
RecOr(n) == \\/ IF n = 0 THEN h = 1 ELSE RecOr(n - 1)
            \\/ IF n = 0 THEN 1 \\div (x - x) = 0 ELSE x >= 0
RecTwice == RecOr(1)
====
";

const HIDDEN_ERROR_CASES: [(&str, &str); 12] = [
    (
        "err-len",
        "INIT Init\nNEXT Next\nINVARIANT ErrLen\nCHECK_DEADLOCK FALSE\n",
    ),
    ("err-next", "INIT Init\nNEXT NextErr\n"),
    // Nothing configured to check: the success still says that `Next`
    // raises no error.
    (
        "err-next-only",
        "INIT Init\nNEXT NextErr\nCHECK_DEADLOCK FALSE\n",
    ),
    // An error after an undecided operand, in a junction reached again
    // through the same expression: by an operator called twice, a `LET`
    // operator and a `RECURSIVE` one.
    (
        "op-twice",
        "INIT Init\nNEXT Next\nINVARIANT OpTwice\nCHECK_DEADLOCK FALSE\n",
    ),
    (
        "let-twice",
        "INIT Init\nNEXT Next\nINVARIANT LetTwice\nCHECK_DEADLOCK FALSE\n",
    ),
    (
        "rec-twice",
        "INIT Init\nNEXT Next\nINVARIANT RecTwice\nCHECK_DEADLOCK FALSE\n",
    ),
    ("inv-let", "INIT InitLet\nNEXT NextLet\nINVARIANT InvLet\n"),
    (
        "pending",
        "INIT Init\nNEXT Next\nINVARIANT Pend\nCHECK_DEADLOCK FALSE\n",
    ),
    // A string under `+`: `h` is a string in every state of the class, and
    // `h + 1` is evaluated only when `h` is "b", a merged state.
    (
        "str-plus",
        "INIT InitS\nNEXT NextS\nINVARIANT StrPlus\nCHECK_DEADLOCK FALSE\n",
    ),
    // `F[h]` with `h` outside `F`'s domain in the merged state: the two
    // applications are the same term, but one that can fail.
    (
        "apply",
        "INIT Init\nNEXT Next\nINVARIANT ApplyOut\nCHECK_DEADLOCK FALSE\n",
    ),
    // `h` is 1 in the kept state and a string in the merged one.
    (
        "mixed-eq",
        "INIT Init\nNEXT NextK\nINVARIANT MixEq\nCHECK_DEADLOCK FALSE\n",
    ),
    // As `mixed-eq`, with no disjunct that decides: whether `"a" = 2` is
    // unspecified (ADR 0172), so the default profile stops there too.
    (
        "mixed-eq-open",
        "INIT Init\nNEXT NextK\nINVARIANT MixOpen\nCHECK_DEADLOCK FALSE\n",
    ),
];

#[test]
fn an_error_only_a_merged_state_raises_is_reported() {
    for (tag, cfg) in HIDDEN_ERROR_CASES {
        let plain = spec(&format!("{tag}-plain"), HIDDEN_ERRORS, cfg);
        let viewed = spec(tag, HIDDEN_ERRORS, &format!("{cfg}VIEW View\n"));
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let at = format!("{tag} {compat_tlc}/W{workers}");
                let want = run(&plain, compat_tlc, workers);
                if tag == "mixed-eq" && !compat_tlc {
                    // `"a" # 2` is no error in the default profile but a
                    // value TLA+ leaves unspecified, and `x >= 0` makes the
                    // disjunction TRUE in every model (strong Kleene, ADR
                    // 0172): with or without the VIEW the check succeeds.
                    assert_eq!(want["verdict"], "success", "{at}: {want}");
                    let d = run(&viewed, compat_tlc, workers);
                    assert_eq!(d["verdict"], "success", "{at}: {d}");
                    continue;
                }
                assert_ne!(want["verdict"], "success", "{at}: {want}");
                let d = run(&viewed, compat_tlc, workers);
                assert_eq!(d["verdict"], want["verdict"], "{at}: {d}");
                assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}: {d}");
            }
        }
    }
}

/// Under `--compat=tlc` a set's kind says nothing of its elements, and TLC
/// refuses to compare `{1}` with `{"a"}`: the merged state's `h # {2}`
/// fails there, so the certificate does not compute it and the run checks
/// the graph without the VIEW. The default profile answers as it does
/// without the VIEW.
#[test]
fn comparing_sets_of_different_elements_is_not_computed_under_tlc_comparisons() {
    let module = "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLES x, h
View == x
Init == x = 0 /\\ h = {1}
Next == x = 0 /\\ x' = 1 /\\ (h' = {1} \\/ h' = {\"a\"})
InitT == x = 0 /\\ h = <<{1}>>
NextT == x = 0 /\\ x' = 1 /\\ (h' = <<{1}>> \\/ h' = <<{\"a\"}>>)
Neq == h # {2} \\/ x >= 0
NeqT == h # <<{2}>> \\/ x >= 0
InitC == x = 0 /\\ h = {1}
NextC == x' = x /\\ h' = {\"a\"}
Tup == <<h, 1>> # <<{1}, 2>>
Rec == \\A i \\in {1} : [a |-> h, b |-> i] # [a |-> {1}, b |-> 2]
Mem == [a |-> h, b |-> 1] \\notin {[a |-> {1}, b |-> 2], [a |-> {2}, b |-> 3]}
====
";
    for (tag, cfg) in [
        (
            "set",
            "INIT Init\nNEXT Next\nINVARIANT Neq\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "tuple",
            "INIT InitT\nNEXT NextT\nINVARIANT NeqT\nCHECK_DEADLOCK FALSE\n",
        ),
        // A known component that differs does not decide a comparison
        // whose hidden set component TLC may refuse to compare.
        ("tuple-known", "INIT InitC\nNEXT NextC\nINVARIANT Tup\n"),
        ("record", "INIT InitC\nNEXT NextC\nINVARIANT Rec\n"),
        ("member", "INIT InitC\nNEXT NextC\nINVARIANT Mem\n"),
    ] {
        let plain = spec(&format!("set-kinds-{tag}-plain"), module, cfg);
        let viewed = spec(
            &format!("set-kinds-{tag}"),
            module,
            &format!("{cfg}VIEW View\n"),
        );
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let at = format!("{tag} {compat_tlc}/W{workers}");
                let want = run(&plain, compat_tlc, workers);
                let d = run(&viewed, compat_tlc, workers);
                assert_eq!(d["verdict"], want["verdict"], "{at}: {want} / {d}");
                if compat_tlc {
                    // The run without the VIEW refuses the comparison, and
                    // so does the one that falls back to it.
                    assert_ne!(want["verdict"], "success", "{at}: {want}");
                    let message = d["message"].as_str().unwrap_or_default();
                    assert!(message.contains("a partial operator"), "{at}: {d}");
                }
            }
        }
    }
}

/// A dropped set `h` that holds integers in some states and strings in
/// others, compared under TLC's rules beside a known difference. TLC walks
/// record fields and string-domain functions in interned-name order, not
/// source order, and Core's TLC-profile comparison refuses a shape mismatch
/// in any component, so no component decides while `h` may be compared:
/// the run with the VIEW answers as the run without it, in either order
/// and either profile.
#[test]
fn a_dropped_set_of_varying_elements_keeps_every_tlc_comparison_undecided() {
    for (tag, dummy, inv) in [
        (
            "rec-b-new",
            "[b |-> 0]",
            "[a |-> x + 2, b |-> h] # [a |-> 0, b |-> {\"s\"}]",
        ),
        (
            "rec-b-eq",
            "[b |-> 0]",
            "~([a |-> x + 2, b |-> h] = [a |-> 0, b |-> {\"s\"}])",
        ),
        (
            "rec-mem",
            "[b |-> 0]",
            "[a |-> x + 2, b |-> h] \\notin {[a |-> 0, b |-> {\"s\"}]}",
        ),
        (
            "rec-nest",
            "[b |-> 0]",
            "[a |-> <<x + 2, 1>>, b |-> <<h>>] # [a |-> <<0, 1>>, b |-> <<{\"s\"}>>]",
        ),
        (
            "str-fcn",
            "\"b\"",
            "[k \\in {\"a\", \"b\"} |-> IF k = \"a\" THEN x + 2 ELSE h] \
             # [k \\in {\"a\", \"b\"} |-> IF k = \"a\" THEN 0 ELSE {\"s\"}]",
        ),
        ("tup-known-first", "0", "<<x + 2, h>> # <<0, {\"s\"}>>"),
        (
            "rec-a",
            "[a |-> 0]",
            "[a |-> x + 2, b |-> h] # [a |-> 0, b |-> {\"s\"}]",
        ),
    ] {
        let module = format!(
            "---- MODULE ViewLive ----
EXTENDS Integers, FiniteSets
VARIABLES x, h
View == x
Init == x = 0 /\\ h = {{\"t\"}}
Next == x' = 1 - x /\\ (h' = {{\"t\"}} \\/ h' = {{1}})
Dummy == {dummy}
Inv == {inv}
====
"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let plain = spec(&format!("varying-{tag}-plain"), &module, cfg);
        let viewed = spec(
            &format!("varying-{tag}"),
            &module,
            &format!("{cfg}VIEW View\n"),
        );
        for compat_tlc in [false, true] {
            let at = format!("{tag} {compat_tlc}");
            let want = run(&plain, compat_tlc, 1);
            let d = run(&viewed, compat_tlc, 1);
            assert_eq!(d["verdict"], want["verdict"], "{at}: {want} / {d}");
            if compat_tlc {
                assert_ne!(want["verdict"], "success", "{at}: {want}");
            } else {
                assert_eq!(want["verdict"], "success", "{at}: {want}");
            }
        }
    }
}

/// A fairness subscript `<<x, h>>` with a dropped set `h`. In the default
/// profile `x`, which every step changes, decides the comparison, so the
/// VIEW is certified and the run keeps the quotient's two classes. Under
/// `--compat=tlc` the two sides' sets may hold values of different shapes as
/// far as the certificate knows, a comparison Core refuses, so the run checks
/// the concrete graph and gives the same verdict; that leg uses a smaller
/// powerset so the concrete graph stays quick in a debug build.
#[test]
fn a_fairness_subscript_over_a_dropped_set_is_certified_by_a_known_component() {
    let module = |n: u32| {
        format!(
            "---- MODULE ViewLive ----
EXTENDS Integers, FiniteSets
VARIABLES x, h
vars == <<x, h>>
View == x
Init == x = 0 /\\ h = {{}}
Next == x' = 1 - x /\\ h' \\in SUBSET (1..{n})
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Toggles == []<>(x = 1)
====
"
        )
    };
    let cfg = "SPECIFICATION Spec\nPROPERTY Toggles\nVIEW View\n";
    let s = spec("fair-subscript", &module(11), cfg);
    let start = Instant::now();
    let d = run(&s, false, 1);
    let elapsed = start.elapsed();
    assert_eq!(d["verdict"], "success", "{d}");
    assert_eq!(d["statistics"]["distinct"], 2, "{d}");
    assert!(d["view_liveness"].is_null(), "{d}");
    assert!(elapsed < Duration::from_secs(10), "{elapsed:?}");
    let s = spec("fair-subscript-compat", &module(6), cfg);
    let d = run(&s, true, 1);
    assert_eq!(d["verdict"], "success", "{d}");
    assert_eq!(d["statistics"]["distinct"], 128, "{d}");
    assert_eq!(d["view_liveness"]["effective"], "concrete", "{d}");
}

/// A VIEW used as an abstraction, `x % 2` over a counter that grows forever,
/// with nothing configured to check: a merged state's step is not proved
/// alike, and the concrete graph does not finish, so the run is refused by
/// name, without blaming temporal properties it does not have.
#[test]
fn an_abstracting_view_without_properties_is_refused_for_what_it_is() {
    let s = spec(
        "abstraction",
        "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLE x
View == x % 2
Init == x = 0
Next == x' = x + 1
====
",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW View\n",
    );
    for compat_tlc in [false, true] {
        let req = CheckRequest {
            config: Some(s.file.with_extension("cfg")),
            file: s.file.clone(),
            compat_tlc,
            workers: Some(1),
            seed: Some(0),
            max_states: Some(1000),
            ..CheckRequest::default()
        };
        let d = check_file(&req).expect("check runs").to_json();
        let message = d["message"].as_str().unwrap_or_default();
        assert_eq!(d["verdict"], "unsupported", "{d}");
        assert!(
            message.starts_with("a VIEW whose classes may differ: "),
            "{d}"
        );
        assert!(!message.contains("temporal"), "{d}");
        assert!(
            message.ends_with(
                "; the concrete graph did not finish within the run's budget or 1000 states"
            ),
            "{d}"
        );
    }
}

/// `[f EXCEPT ![h] = 1 \\div h]` with a dropped `h`: the update runs, and
/// fails, in the merged state where `h` is 0, so the certificate does not
/// compute the `EXCEPT`, whether a known component of a tuple or a set
/// around it would decide the comparison. In an invariant, in `Next`, and
/// in a `CONSTRAINT` or `ACTION_CONSTRAINT` alone, the run checks the graph
/// without the VIEW and reports the error.
const EXCEPT_ERRORS: &str = "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
View == x
f == [i \\in -5..5 |-> 0]
Init == x = 0 /\\ h = 1
Next == x' = x /\\ h' = 0
Down == x' = x /\\ h' = h - 1
Ex == <<[f EXCEPT ![h] = 1 \\div h], 1>> # <<f, 2>>
ExSet == ({[f EXCEPT ![h] = 1 \\div h]} # {}) \\/ TRUE
NextEx == Next /\\ Ex
Con == <<[f EXCEPT ![h] = 1 \\div (h + 1)], 1>> # <<f, 2>>
ACon == <<[f EXCEPT ![h'] = 1 \\div (h' + 1)], 1>> # <<f, 2>>
====
";

const EXCEPT_ERROR_CASES: [(&str, &str); 5] = [
    ("except-inv", "INIT Init\nNEXT Next\nINVARIANT Ex\n"),
    ("except-set", "INIT Init\nNEXT Next\nINVARIANT ExSet\n"),
    ("except-next", "INIT Init\nNEXT NextEx\n"),
    (
        "except-constraint",
        "INIT Init\nNEXT Down\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
    ),
    (
        "except-action-constraint",
        "INIT Init\nNEXT Down\nACTION_CONSTRAINT ACon\nCHECK_DEADLOCK FALSE\n",
    ),
];

#[test]
fn an_update_at_a_dropped_key_is_not_computed() {
    for (tag, cfg) in EXCEPT_ERROR_CASES {
        let plain = spec(&format!("{tag}-plain"), EXCEPT_ERRORS, cfg);
        let viewed = spec(tag, EXCEPT_ERRORS, &format!("{cfg}VIEW View\n"));
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let at = format!("{tag} {compat_tlc}/W{workers}");
                let want = run(&plain, compat_tlc, workers);
                assert_ne!(want["verdict"], "success", "{at}: {want}");
                let d = run(&viewed, compat_tlc, workers);
                assert_eq!(d["verdict"], want["verdict"], "{at}: {d}");
                assert_eq!(d["view_liveness"]["effective"], "concrete", "{at}: {d}");
            }
        }
    }
}

/// The safety route certifies a `VIEW` on the graph its search captured,
/// and, with an explicit store reclamation trigger, which a capture does
/// not run with, on classes it rebuilds. Both give the same answers: a
/// success for an invariant of the kept data and for deadlock, and the
/// concrete graph's violation for an invariant of the dropped data.
#[test]
fn the_captured_and_rebuilt_view_classes_give_the_same_answers() {
    let module = "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLES x, h
View == x
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
Kept == x \\in {0, 1}
Dropped == h # 2
====
";
    let cases = [
        ("kept", "INVARIANT Kept\n", "success", None),
        ("deadlock", "", "success", None),
        (
            "dropped",
            "INVARIANT Dropped\n",
            "invariant-violation",
            Some("concrete"),
        ),
    ];
    for (name, inv, verdict, effective) in cases {
        let s = spec(
            &format!("routes-{name}"),
            module,
            &format!("INIT Init\nNEXT Next\n{inv}VIEW View\n"),
        );
        for (route, compact) in [("captured", None), ("rebuilt", Some(64 << 20))] {
            for compat_tlc in [false, true] {
                for workers in [1, 4] {
                    let at = format!("{name}/{route} {compat_tlc}/W{workers}");
                    let req = CheckRequest {
                        config: Some(s.file.with_extension("cfg")),
                        file: s.file.clone(),
                        compat_tlc,
                        workers: Some(workers),
                        seed: Some(0),
                        store_compact_bytes: compact,
                        ..CheckRequest::default()
                    };
                    let d = check_file(&req).expect("check runs").to_json();
                    assert_eq!(d["verdict"], verdict, "{at}: {d}");
                    match effective {
                        None => assert!(d["view_liveness"].is_null(), "{at}: {d}"),
                        Some(e) => assert_eq!(d["view_liveness"]["effective"], e, "{at}: {d}"),
                    }
                }
            }
        }
    }
}

/// A VIEW run with deadlock checking proves "has a successor" for every
/// class without a cap on the classes: 1,100,000 views of a counter whose
/// dropped bit flips on every step.
#[test]
fn deadlock_checking_certifies_a_large_view() {
    let s = spec(
        "big",
        "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, c
Init == x = 0 /\\ c = 0
Next == x' = (x + 1) % 1100000 /\\ c' = 1 - c
View == x
====
",
        "INIT Init\nNEXT Next\nVIEW View\n",
    );
    let d = run(&s, false, 1);
    assert_eq!(d["verdict"], "success", "{d}");
    assert_eq!(d["statistics"]["distinct"], 1_100_000, "{d}");
    assert!(d["view_liveness"].is_null(), "{d}");
}

/// Runs `s` in the default profile with a time limit; the result and how
/// long the run took.
fn timed(s: &Spec, limit: Option<Duration>) -> (Value, Duration) {
    let mut req = CheckRequest {
        config: Some(s.file.with_extension("cfg")),
        file: s.file.clone(),
        workers: Some(1),
        seed: Some(0),
        ..CheckRequest::default()
    };
    if let Some(limit) = limit {
        req.time_limit = BudgetSetting::Explicit(limit);
    }
    let start = Instant::now();
    let report = check_file(&req).expect("check runs");
    let mut d = report.to_json();
    d["exit"] = Value::from(report.exit_code());
    (d, start.elapsed())
}

#[test]
fn recursion_over_dropped_data_stops_at_the_time_limit() {
    // Over a hidden `h`, `n = 0` never decides, so each call of `G` branches
    // twice without end: the run's time limit must reach the hidden
    // evaluation.
    let s = spec(
        "recursion",
        "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
RECURSIVE G(_)
G(n) == n = 0 \\/ G(n - 1) \\/ G(n - 1)
Init == x = 0 /\\ h = 3
Next == G(h) /\\ x' = 1 - x /\\ h' = h
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
View == x
Toggles == []<>(x = 1)
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Toggles\n",
    );
    let (d, took) = timed(&s, Some(Duration::from_secs(2)));
    assert_ne!(d["verdict"], "success", "{d}");
    let text = d.to_string();
    assert!(
        d["verdict"] == "stopped" || text.contains("could not certify the VIEW"),
        "{d}"
    );
    assert!(took < Duration::from_secs(30), "took {took:?}: {d}");
    // Without a time limit, the nesting limit or the work budget refuses.
    let (d, took) = timed(&s, None);
    assert!(d.to_string().contains("could not certify the VIEW"), "{d}");
    assert!(took < Duration::from_secs(120), "took {took:?}: {d}");
}

#[test]
fn many_initial_states_respect_the_time_limit() {
    // Each initial state finds its class by VIEW value, and the certificate
    // polls the run's budget while it does.
    let s = spec(
        "many-init",
        "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Init == x \\in 0..60000 /\\ h = 0
Next == x' = x /\\ h' = 1 - h
Spec == Init /\\ [][Next]_vars
View == x
Kept == []<>(x >= 0)
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Kept\n",
    );
    let (d, took) = timed(&s, Some(Duration::from_secs(3)));
    assert!(
        d["verdict"] == "stopped" || d["verdict"] == "success",
        "{d}"
    );
    assert!(took < Duration::from_secs(20), "took {took:?}: {d}");
}

/// `d` is the run's budget stop.
fn assert_stopped(d: &Value) {
    assert_eq!(d["verdict"], "stopped", "{d}");
    assert_eq!(d["exit"], 5, "{d}");
}

#[test]
fn a_time_limit_inside_a_hidden_if_branch_stops_the_run() {
    // `h = 0` is undecided, so both branches of the inner IF evaluate, each
    // calling `G` twice: the time limit lands inside an IF branch.
    let s = spec(
        "if-heavy",
        "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
RECURSIVE G(_)
G(n) == IF n = 0 THEN TRUE ELSE IF h = 0 THEN G(n - 1) /\\ G(n - 1) ELSE G(n - 1) /\\ G(n - 1)
Init == x = 0 /\\ h = 1
Next == (G(10) = TRUE) /\\ x' = (x + 1) % 400 /\\ h' = h
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
View == x
Toggles == []<>(x = 1)
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Toggles\n",
    );
    let (d, took) = timed(&s, Some(Duration::from_secs(3)));
    assert_stopped(&d);
    assert!(took < Duration::from_secs(30), "took {took:?}: {d}");
}

#[test]
fn a_time_limit_while_checking_initial_states_stops_the_run() {
    // Each initial state's VIEW is costly to evaluate, so the limit lands in
    // the certificate's initial-state step.
    let s = spec(
        "init-heavy",
        "---- MODULE ViewLive ----
EXTENDS Integers, FiniteSets
VARIABLES x, h
vars == <<x, h>>
Cost == Cardinality({p \\in (0..150) \\X (0..150) : p[1] + p[2] = x})
Init == x = 0 /\\ h \\in 0..3000
Next == x' = x /\\ h' = h
Spec == Init /\\ [][Next]_vars
View == <<x, Cost>>
Kept == []<>(x = 0)
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Kept\n",
    );
    let (d, took) = timed(&s, Some(Duration::from_secs(5)));
    assert_stopped(&d);
    assert!(took < Duration::from_secs(40), "took {took:?}: {d}");
}

#[test]
fn a_time_limit_anywhere_after_the_search_is_a_stop() {
    // Wherever the limit lands (reading the graph, the certificate, the
    // analysis), the run stops or completes: it is never a refusal and never
    // a violation.
    let s = spec(
        "many-init-sweep",
        "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Init == x \\in 0..300000 /\\ h = 0
Next == x' = x /\\ h' = 1 - h
Spec == Init /\\ [][Next]_vars
View == x
Kept == []<>(x >= 0)
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Kept\n",
    );
    for ms in [600, 1000, 1400, 1900, 2600, 3500] {
        let (d, _) = timed(&s, Some(Duration::from_millis(ms)));
        if d["verdict"] == "stopped" {
            assert_stopped(&d);
        } else {
            assert_eq!(d["verdict"], "success", "at {ms} ms: {d}");
        }
    }
}

#[test]
fn a_recursive_function_over_dropped_data_is_linear_in_its_domain() {
    // `IF h = 0` is undecided, so every key of `f` is evaluated; each
    // application tests membership in a 50001-element domain.
    let s = spec(
        "rec-domain",
        "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
f[n \\in 0..50000] == IF h = 0 THEN 0 ELSE IF n = 0 THEN 0 ELSE f[n - 1]
Init == x = 0 /\\ h = 0
Next == f[0] = 0 /\\ x' = 1 - x /\\ h' = h
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
View == x
Toggles == []<>(x = 1)
====
",
        "SPECIFICATION Spec\nVIEW View\nPROPERTY Toggles\n",
    );
    let (d, took) = timed(&s, None);
    assert_eq!(d["verdict"], "success", "{d}");
    assert!(took < Duration::from_secs(60), "took {took:?}: {d}");
}

/// The VIEW repeats `f[1]` and never reads `f[2]`, which the loop changes: the
/// lasso closes on the VIEW, and the proof must still hide `f[2]`.
#[test]
fn a_view_that_repeats_a_part_still_drops_the_parts_it_never_reads() {
    // `va` reads `f[2]` only under a test of `f[1]`, which is never 0, so
    // `f[2]` hidden alone never reaches the VIEW.
    for (tag, domain, start, view) in [
        ("vrdup", "1..2", "0", "<<x, f[1], f[1]>>"),
        ("vrhalf", "1..4", "0", "[p |-> x, q |-> f[1], r |-> f[1]]"),
        ("va", "1..2", "1", "<<x, IF f[1] = 0 THEN f[2] ELSE 0>>"),
    ] {
        let module = format!(
            "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, f
vars == <<x, f>>
Init == x = 0 /\\ f = [i \\in {domain} |-> {start}]
Next == x' = 1 - x /\\ f' = [f EXCEPT ![2] = (@ + 1) % 3]
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
View == {view}
Never == []<>(x = 2)
====
"
        );
        let s = spec(
            tag,
            &module,
            "SPECIFICATION Spec\nVIEW View\nPROPERTY Never\n",
        );
        for compat_tlc in [false, true] {
            let d = run(&s, compat_tlc, 1);
            assert_eq!(d["verdict"], "liveness-violation", "{tag}: {d}");
            assert_eq!(d["property"], "Never", "{tag}: {d}");
            let trace = &d["counterexample"]["trace"];
            let opts = dive_api::trace::TraceOptions {
                compat_tlc,
                ..dive_api::trace::TraceOptions::default()
            };
            let model =
                dive_api::trace::SpecModel::load(&s.file, &s.file.with_extension("cfg"), &opts)
                    .expect("binds");
            let doc = dive_api::trace::TraceDoc::from_json(trace).expect("reads");
            assert_eq!(
                model.validate(&doc).validation,
                dive_api::trace::Validation::Valid,
                "{tag}: {d}"
            );
        }
    }
}

/// From the class `x = 0`, `Stay` changes only the dropped `y`, so the
/// quotient word loops on that class through a step into itself. The lasso
/// closes on its own first state, by a stutter with `Stay`'s atoms, and stays
/// concrete rather than closing on the VIEW.
const TWIN_STUTTER: &str = "---- MODULE ViewLive ----
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
Stay == x' = x /\\ y' = 1
Go == x = 0 /\\ x' = 1 /\\ y' = 0
Next == Stay \\/ Go
Spec == Init /\\ [][Next]_vars
P == []<><<Go>>_vars
View == x
====
";

#[test]
fn a_loop_through_a_step_into_its_own_class_closes_on_its_first_state() {
    let s = spec(
        "twin-stutter",
        TWIN_STUTTER,
        "SPECIFICATION Spec\nPROPERTY P\nVIEW View\n",
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let d = run(&s, compat_tlc, workers);
            assert_eq!(d["verdict"], "liveness-violation", "{d}");
            assert_eq!(d["property"], "P", "{d}");
            assert_validated(&s.file, &s.file.with_extension("cfg"), compat_tlc, &d);
        }
    }
}

/// The VIEW drops `h`. `<<B>>_h` with `B` false on every step is false
/// without reading `h`, so the loop still closes on the VIEW. In the control,
/// `[B]_h` with `B` false needs `h`: the loop must not close on the VIEW.
#[test]
fn an_action_that_decides_its_subscripted_form_skips_the_subscript_on_a_view_loop() {
    for (tag, prop, view_closed) in [
        ("subfalse", "[]<>(x = 2) \\/ []<><<B>>_h", true),
        ("subboxed", "[]<>(x = 2) \\/ <>[][B]_h", false),
    ] {
        let module = format!(
            "---- MODULE ViewLive ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
B == x = 5 /\\ x' = x
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
View == x
Prop == {prop}
====
"
        );
        let s = spec(
            tag,
            &module,
            "SPECIFICATION Spec\nVIEW View\nPROPERTY Prop\n",
        );
        for compat_tlc in [false, true] {
            let d = run(&s, compat_tlc, 1);
            if !view_closed && d["verdict"] == "unsupported" {
                continue;
            }
            assert_eq!(d["verdict"], "liveness-violation", "{tag}: {d}");
            assert_eq!(d["property"], "Prop", "{tag}: {d}");
            let trace = &d["counterexample"]["trace"];
            let closure = if view_closed { "view" } else { "concrete" };
            assert_eq!(trace["closure"], closure, "{tag}: {d}");
            let opts = dive_api::trace::TraceOptions {
                compat_tlc,
                ..dive_api::trace::TraceOptions::default()
            };
            let model =
                dive_api::trace::SpecModel::load(&s.file, &s.file.with_extension("cfg"), &opts)
                    .expect("binds");
            let doc = dive_api::trace::TraceDoc::from_json(trace).expect("reads");
            assert_eq!(
                model.validate(&doc).validation,
                dive_api::trace::Validation::Valid,
                "{tag}: {d}"
            );
        }
    }
}

/// Under a `VIEW`, the search checks invariants only on a successor whose
/// `VIEW` value is new. The step from (x=0, h=0) to (x=0, h=1) falsifies the
/// action property, and its successor's `VIEW` value is the first state's, so
/// `Inv`, false there, is never checked (issue #1892). The validator must
/// accept that trace, also when a temporal property sends the check through
/// the liveness route.
#[test]
fn an_action_violation_into_a_seen_view_value_validates() {
    for (tag, extra, properties) in [
        ("asi", "", "PROPERTY ActP\n"),
        (
            "asi-live",
            "Live == <>(x = 0)\n",
            "PROPERTY ActP\nPROPERTY Live\n",
        ),
        (
            "asi-both",
            "P == [](h = 0) /\\ [][h' = h]_vars\n",
            "PROPERTY P\n",
        ),
    ] {
        let module = format!(
            "---- MODULE ViewLive ----
EXTENDS Naturals
VARIABLES x, h
vars == <<x, h>>
View == x
Init == x = 0 /\\ h = 0
Next == x' = x /\\ h' = 1 - h
Spec == Init /\\ [][Next]_vars
Inv == h = 0
ActP == [][h' = h]_vars
{extra}====
"
        );
        let s = spec(
            tag,
            &module,
            &format!("SPECIFICATION Spec\nINVARIANT Inv\n{properties}VIEW View\n"),
        );
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let d = run(&s, compat_tlc, workers);
                assert_eq!(d["verdict"], "action-property-violation", "{tag}: {d}");
                let trace = dive_api::trace::TraceDoc::from_json(&d["counterexample"]["trace"])
                    .expect("trace document");
                let model = dive_api::trace::SpecModel::load(
                    &s.file,
                    &s.file.with_extension("cfg"),
                    &dive_api::trace::TraceOptions {
                        compat_tlc,
                        ..dive_api::trace::TraceOptions::default()
                    },
                )
                .expect("independent model");
                assert_eq!(
                    model.try_validate(&trace).expect("validation").validation,
                    dive_api::trace::Validation::Valid,
                    "{tag}: {d}"
                );
            }
        }
    }
}

/// A comparison operand for
/// [`generated_comparisons_under_a_view_answer_as_without_it`].
#[derive(Clone)]
enum Operand {
    Leaf(&'static str),
    Tuple(Vec<Operand>),
    Record(Vec<(&'static str, Operand)>),
    /// A function of domain `{"a", "b"}`.
    Strings(Box<Operand>, Box<Operand>),
}

impl std::fmt::Display for Operand {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let join = |parts: Vec<String>| parts.join(", ");
        match self {
            Self::Leaf(l) => f.write_str(l),
            Self::Tuple(t) => write!(
                f,
                "<<{}>>",
                join(t.iter().map(ToString::to_string).collect())
            ),
            Self::Record(r) => write!(
                f,
                "[{}]",
                join(r.iter().map(|(k, v)| format!("{k} |-> {v}")).collect())
            ),
            Self::Strings(a, b) => {
                write!(
                    f,
                    "[s \\in {{\"a\", \"b\"}} |-> IF s = \"a\" THEN {a} ELSE {b}]"
                )
            }
        }
    }
}

/// A small deterministic generator of [`Operand`]s.
struct Operands(u64);

impl Operands {
    fn next(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % n as u64).unwrap_or(0)
    }

    /// A leaf: kept (`x`), dropped (`h`, a set of strings or of integers,
    /// and `k`, an integer) or known.
    fn leaf(&mut self) -> Operand {
        const LEAVES: [&str; 10] = [
            "x",
            "x + 2",
            "h",
            "h",
            "k",
            "0",
            "\"s\"",
            "{\"s\"}",
            "{1}",
            "<<\"s\">>",
        ];
        Operand::Leaf(LEAVES[self.next(LEAVES.len())])
    }

    /// An operand of at most `depth` levels: tuples, records and
    /// string-domain functions over leaves.
    fn operand(&mut self, depth: usize) -> Operand {
        match if depth == 0 { 0 } else { self.next(4) } {
            1 => Operand::Tuple(
                (0..=self.next(3))
                    .map(|_| self.operand(depth - 1))
                    .collect(),
            ),
            2 => {
                let mut fields = Vec::new();
                for k in ["a", "b", "c"] {
                    if self.next(3) > 0 {
                        fields.push((k, self.operand(depth - 1)));
                    }
                }
                if fields.is_empty() {
                    fields.push(("a", self.operand(depth - 1)));
                }
                Operand::Record(fields)
            }
            3 => Operand::Strings(
                Box::new(self.operand(depth - 1)),
                Box::new(self.operand(depth - 1)),
            ),
            _ => self.leaf(),
        }
    }

    /// `o` perturbed: leaves replaced, tuples lengthened or shortened, and
    /// record fields dropped, added or renamed, so that the two sides of a
    /// comparison share most of their structure.
    fn perturb(&mut self, o: &Operand) -> Operand {
        match o {
            _ if self.next(8) == 0 => self.operand(1),
            Operand::Leaf(_) if self.next(2) == 0 => self.leaf(),
            Operand::Leaf(_) => o.clone(),
            Operand::Tuple(t) => {
                let mut t: Vec<Operand> = t.iter().map(|v| self.perturb(v)).collect();
                match self.next(4) {
                    0 => t.push(self.leaf()),
                    1 if t.len() > 1 => {
                        t.pop();
                    }
                    _ => {}
                }
                Operand::Tuple(t)
            }
            Operand::Record(r) => {
                let mut r: Vec<(&'static str, Operand)> =
                    r.iter().map(|(k, v)| (*k, self.perturb(v))).collect();
                match self.next(4) {
                    0 if r.len() > 1 => {
                        r.pop();
                    }
                    1 if !r.iter().any(|(k, _)| *k == "d") => r.push(("d", self.leaf())),
                    2 => {
                        if let Some(last) = r.last_mut()
                            && !matches!(last.0, "d" | "e")
                        {
                            last.0 = "e";
                        }
                    }
                    _ => {}
                }
                Operand::Record(r)
            }
            Operand::Strings(a, b) => {
                Operand::Strings(Box::new(self.perturb(a)), Box::new(self.perturb(b)))
            }
        }
    }
}

/// Generated comparisons of kept and dropped data under `View == x`, where
/// the elements of a dropped set vary in kind across a class (a dropped part
/// whose own kind varies already sends the run to the concrete graph): in
/// both profiles a run with
/// the VIEW succeeds only when the run without it does, and otherwise both
/// do not succeed (only a success is certified; D-058). Under
/// `--compat=tlc` Core refuses to compare values of different shapes, in
/// any component, so this is the convergence check for the certificate's
/// TLC comparisons.
#[test]
fn generated_comparisons_under_a_view_answer_as_without_it() {
    let mut g = Operands(0x9e37_79b9_7f4a_7c15);
    let mut certified = [0usize; 2];
    let mut refused = [0usize; 2];
    for i in 0..300 {
        let l = g.operand(2);
        let r = g.perturb(&l);
        let inv = match g.next(3) {
            0 => format!("{l} # {r}"),
            1 => format!("~({l} = {r})"),
            _ => format!("{l} \\notin {{{r}}}"),
        };
        let module = format!(
            "---- MODULE ViewLive ----
EXTENDS Integers, FiniteSets
VARIABLES x, h, k
View == x
Init == x = 0 /\\ h = {{\"t\"}} /\\ k = 1
Next == /\\ x' = 1 - x
        /\\ h' = {{\"t\"}} \\/ h' = {{1}}
        /\\ k' = 1 \\/ k' = 2
Inv == {inv}
====
"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let plain = spec(&format!("generated-{i}-plain"), &module, cfg);
        let viewed = spec(
            &format!("generated-{i}"),
            &module,
            &format!("{cfg}VIEW View\n"),
        );
        for (p, compat_tlc) in [false, true].into_iter().enumerate() {
            let want = run(&plain, compat_tlc, 1);
            let d = run(&viewed, compat_tlc, 1);
            let at = format!("{i} {compat_tlc} `{inv}`: {want} / {d}");
            if d["verdict"] == "success" {
                assert_eq!(want["verdict"], "success", "{at}");
                if d["view_liveness"].is_null() {
                    certified[p] += 1;
                }
            } else {
                assert_ne!(want["verdict"], "success", "{at}");
            }
            if want["verdict"] == "unsupported" {
                refused[p] += 1;
            }
        }
    }
    eprintln!("certified {certified:?}, refused without the VIEW {refused:?}");
    // The generator reaches both outcomes: certified successes in both
    // profiles, and comparisons Core refuses under TLC comparisons.
    assert!(certified[0] > 0 && certified[1] > 0, "{certified:?}");
    assert!(refused[1] > 0, "{refused:?}");
}

/// A comparison TLA+ leaves open on data the `VIEW` drops: `"a" = 1` decides
/// whether `[a |-> f] = <<k>>`, so the certificate may not answer FALSE for
/// the merged state from the domains alone. With and without the VIEW the
/// check stops with `unspecified-value` (D-062).
#[test]
fn an_open_domain_comparison_on_dropped_data_is_not_certified() {
    let module = "---- MODULE ViewLive ----
EXTENDS Integers, FiniteSets
VARIABLES x, h, k
View == x
Init == x = 0 /\\ h = {\"t\"} /\\ k = 1
Next == /\\ x' = 1 - x
        /\\ h' = {\"t\"} \\/ h' = {1}
        /\\ k' = 1 \\/ k' = 2
Inv == ~([a |-> [s \\in {\"a\", \"b\"} |-> IF s = \"a\" THEN k ELSE x]] = <<k>>)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let plain = spec("open-domain-plain", module, cfg);
    let viewed = spec("open-domain", module, &format!("{cfg}VIEW View\n"));
    let want = run(&plain, false, 1);
    assert_eq!(want["verdict"], "evaluation-error", "{want}");
    assert!(
        want["message"]
            .as_str()
            .is_some_and(|m| m.contains("unspecified-value: ")),
        "{want}"
    );
    let d = run(&viewed, false, 1);
    assert_eq!(d["verdict"], want["verdict"], "{d}");
    assert_eq!(d["message"], want["message"], "{d}");
}
