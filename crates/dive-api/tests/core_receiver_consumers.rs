//! Canonical set construction, symbolic domains and independently replayable words.
use crate::agreed;
const AGREED: &str = include_str!("fixtures/agreed/core_receiver_consumers.json");
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file, check_file_core_opts};
use serde_json::{Value, json};
use std::path::PathBuf;

fn facts(report: &dive_api::CheckReport) -> Value {
    let doc = report.to_json();
    json!({"verdict": doc["verdict"], "property": doc["property"],
        "statistics": doc["statistics"], "tlc": doc["tlc"],
        "exit": report.exit_code_for(ExitConvention::Tlc)})
}

fn request(name: &str, compat_tlc: bool) -> CheckRequest {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/core-receiver-consumers")
        .join(format!("{name}.tla"));
    CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        compat_tlc,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..Default::default()
    }
}

#[test]
fn product_sequence_ranges_and_mapped_subsets_match_reference()
-> Result<(), Box<dyn std::error::Error>> {
    for name in [
        "SeqProduct",
        "SeqProductSkipRaw",
        "MappedSubsets",
        "MappedEmptySubsets",
    ] {
        for compat_tlc in [false, true] {
            let request = request(name, compat_tlc);
            let reference = check_file(&request)?;
            // Under --compat=tlc only the retired reference engine ran these
            // two (#791, #910); Core refuses them, checked below.
            let refused = compat_tlc && matches!(name, "SeqProductSkipRaw" | "MappedEmptySubsets");
            if !refused {
                assert_eq!(reference.verdict(), "success");
            }
            for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
                let core = check_file_core_opts(&request, switches)?;
                assert_eq!(core.to_json()["engine"], "core");
                if refused {
                    assert_eq!(core.verdict(), "unsupported");
                    continue;
                }
                agreed::check_eq(
                    AGREED,
                    "product_sequence_ranges_and_mapped_subsets_match_reference/0",
                    &(facts(&core)),
                    &(facts(&reference)),
                );
            }
        }
    }
    Ok(())
}

#[test]
fn product_non_tuple_errors_and_demanded_mixed_query_refusals_remain()
-> Result<(), Box<dyn std::error::Error>> {
    for compat_tlc in [false, true] {
        let request = request("SeqProductNonTuple", compat_tlc);
        let reference = check_file(&request)?;
        if compat_tlc {
            assert_eq!(reference.verdict(), "evaluation-error");
            assert_eq!(reference.to_json()["tlc"]["verified"], false);
            for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
                let core = check_file_core_opts(&request, switches)?;
                agreed::check_eq(
                    AGREED,
                    "product_non_tuple_errors_and_demanded_mixed_query_refusals_remain/0",
                    &(facts(&core)),
                    &(facts(&reference)),
                );
                agreed::check_eq(
                    AGREED,
                    "product_non_tuple_errors_and_demanded_mixed_query_refusals_remain/1",
                    &(core.to_json()["message"]),
                    &(reference.to_json()["message"]),
                );
            }
        } else {
            // `(1..0) \X 0` is empty, so `<<x>>` is in no sequence over it
            // whatever `x` is (ADR 0172), where TLC fails on the non-tuple.
            for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
                let core = check_file_core_opts(&request, switches)?;
                assert_eq!(core.verdict(), "invariant-violation", "{switches}");
                agreed::skip("product_non_tuple_errors_and_demanded_mixed_query_refusals_remain/0");
                agreed::skip("product_non_tuple_errors_and_demanded_mixed_query_refusals_remain/1");
            }
        }
        let request = self::request("MappedMixedSubsets", compat_tlc);
        let reference = check_file(&request)?;
        // Under --compat=tlc the retired reference engine reported TLC's
        // evaluation error (#791, #910); Core refuses the mixed-shape set.
        // In the default profile the invariant is FALSE whatever `0 = TRUE`
        // means: `{0, TRUE}` has an element, so it is no subset of `{}`.
        assert_eq!(
            reference.verdict(),
            if compat_tlc {
                "unsupported"
            } else {
                "invariant-violation"
            }
        );
        for switches in ["", "-fold", "-memo", "-hashcons"] {
            let core = check_file_core_opts(&request, switches)?;
            let doc = core.to_json();
            if !compat_tlc {
                agreed::check_eq(
                    AGREED,
                    "product_non_tuple_errors_and_demanded_mixed_query_refusals_remain/2",
                    &(facts(&core)),
                    &(facts(&reference)),
                );
                assert_eq!(doc["verdict"], "invariant-violation", "{doc}");
                let model = SpecModel::load(
                    &request.file,
                    &request.file.with_extension("cfg"),
                    &TraceOptions::default(),
                )?;
                let word = TraceDoc::from_json(&doc["counterexample"]["trace"])?;
                assert!(matches!(
                    model.validate(&word).validation,
                    Validation::Valid
                ));
                continue;
            }
            assert_eq!(doc["verdict"], "unsupported", "{doc}");
            assert!(
                doc["message"]
                    .as_str()
                    .is_some_and(|message| message.contains("set of values of different shapes"))
            );
        }
    }
    Ok(())
}

#[test]
fn mapped_subset_violation_words_validate_and_mutations_fail()
-> Result<(), Box<dyn std::error::Error>> {
    for compat_tlc in [false, true] {
        let request = request("MappedSubsetsViolation", compat_tlc);
        let reference = check_file(&request)?;
        assert_eq!(reference.verdict(), "invariant-violation");
        let model = SpecModel::load(
            &request.file,
            &request.file.with_extension("cfg"),
            &TraceOptions {
                compat_tlc,
                run: Some((0, 0)),
                ..Default::default()
            },
        )?;
        for workers in [1, 4] {
            let request = CheckRequest {
                workers: Some(workers),
                ..request.clone()
            };
            for switches in ["", "-fold,-memo,-hashcons", "-symbolic-member"] {
                let core = check_file_core_opts(&request, switches)?;
                agreed::check_eq(
                    AGREED,
                    "mapped_subset_violation_words_validate_and_mutations_fail/0",
                    &(facts(&core)),
                    &(facts(&reference)),
                );
                let doc = core.to_json();
                let word = TraceDoc::from_json(&doc["counterexample"]["trace"])?;
                assert!(matches!(
                    model.validate(&word).validation,
                    Validation::Valid
                ));
                let mut mutation = doc["counterexample"]["trace"].clone();
                mutation["states"][1]["values"]["x"] = json!(3);
                let mutation = TraceDoc::from_json(&mutation)?;
                assert!(matches!(
                    model.validate(&mutation).validation,
                    Validation::Invalid(_)
                ));
            }
        }
    }
    Ok(())
}

#[test]
fn outer_collection_of_multiple_sets_is_canonical_by_default()
-> Result<(), Box<dyn std::error::Error>> {
    for compat_tlc in [false, true] {
        let request = request("MappedMultipleSubsets", compat_tlc);
        assert_eq!(check_file(&request)?.verdict(), "success");
        for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
            let core = check_file_core_opts(&request, switches)?;
            let doc = core.to_json();
            assert_eq!(doc["verdict"], "success");
            assert_eq!(doc["statistics"]["distinct"], 1);
            assert_eq!(doc["statistics"]["generated"], 2);
        }
    }
    Ok(())
}

/// `(1..x) \X Nat` with `x = 0` is the empty set, also as an element and as a
/// key (#2665). TLC answers all four; Core refuses the keys under
/// `--compat=tlc`.
#[test]
fn a_product_with_an_empty_axis_is_the_empty_set() -> Result<(), Box<dyn std::error::Error>> {
    for (name, exit) in [
        ("CanonicalEmptyOuterOne", 0),
        ("CanonicalEmptyOuterTwo", 12),
        ("CanonicalEmptyKeyOne", 0),
        ("CanonicalEmptyKeyTwo", 12),
    ] {
        for compat_tlc in [false, true] {
            let exit = if compat_tlc && name.contains("Key") {
                3
            } else {
                exit
            };
            let report = check_file(&request(name, compat_tlc))?;
            let found = report.exit_code_for(dive_api::ExitConvention::Tlc);
            assert_eq!(found, exit, "{name}/{compat_tlc}: {}", report.to_json());
        }
    }
    Ok(())
}

#[test]
fn unproved_symbolic_identity_cannot_create_a_verdict_or_error_certificate()
-> Result<(), Box<dyn std::error::Error>> {
    for name in [
        "CanonicalSeqEqual",
        "CanonicalSeqUnequal",
        "CanonicalSeqOuterOne",
        "CanonicalSeqOuterTwo",
    ] {
        let request = request(name, false);
        // Pinned TLC review for #808/#809: Equal/OuterOne hold, while
        // Unequal/OuterTwo fail initially. Unknown identity cannot prove either.
        let reference = check_file(&request)?;
        assert_eq!(reference.verdict(), "unsupported", "{name}");
        for switches in ["", "-fold,-memo,-hashcons"] {
            let core = check_file_core_opts(&request, switches)?;
            assert_eq!(
                core.verdict(),
                "unsupported",
                "{name}: {}",
                core.to_json()["message"]
            );
            assert!(core.to_json()["counterexample"].is_null());
            assert!(core.to_json()["tlc"].is_null());
        }
        let model = SpecModel::load(
            &request.file,
            &request.file.with_extension("cfg"),
            &TraceOptions::default(),
        )?;
        for (version, ending) in [
            (1, json!({"kind": "invariant", "name": "Inv"})),
            (
                2,
                json!({"kind": "invariant-error", "name": "Inv", "ec": "GENERAL"}),
            ),
        ] {
            let word = TraceDoc::from_json(&json!({
                "format": "dive-trace", "version": version, "variables": ["x"],
                "states": [{"action": null, "values": {"x": 0}}],
                "length": 1, "ending": ending,
            }))?;
            assert!(
                matches!(model.validate(&word).validation, Validation::Unsupported(_)),
                "{name}"
            );
        }
    }
    Ok(())
}

#[test]
fn canonical_construction_preserves_symbolic_large_domains()
-> Result<(), Box<dyn std::error::Error>> {
    for compat_tlc in [false, true] {
        for switches in ["", "-fold,-memo,-hashcons"] {
            let core =
                check_file_core_opts(&request("CanonicalLazyDomains", compat_tlc), switches)?;
            assert_eq!(core.verdict(), "success", "{}", core.to_json());
        }
    }
    Ok(())
}

#[test]
fn canonical_mixed_view_words_replay_and_corruptions_fail() -> Result<(), Box<dyn std::error::Error>>
{
    for name in ["MixedView", "MixedViewForward"] {
        let request = request(name, false);
        let model = SpecModel::load(
            &request.file,
            &request.file.with_extension("cfg"),
            &TraceOptions {
                run: Some((0, 0)),
                ..Default::default()
            },
        )?;
        for switches in ["", "-fold,-memo,-hashcons"] {
            let report = check_file_core_opts(&request, switches)?;
            let doc = report.to_json();
            assert_eq!(doc["engine"], "core");
            assert_eq!(doc["verdict"], "invariant-violation", "{doc}");
            assert_eq!(doc["property"], "Inv");
            assert_eq!(doc["statistics"]["distinct"], 4);
            let original = doc["counterexample"]["trace"].clone();
            assert!(matches!(
                model.validate(&TraceDoc::from_json(&original)?).validation,
                Validation::Valid
            ));
            let mut changed = original.clone();
            changed["ending"]["name"] = json!("UnknownInvariant");
            assert!(!matches!(
                model.validate(&TraceDoc::from_json(&changed)?).validation,
                Validation::Valid
            ));
            let mut changed = original.clone();
            changed["states"][3]["values"]["n"] = json!(2);
            assert!(matches!(
                model.validate(&TraceDoc::from_json(&changed)?).validation,
                Validation::Invalid(_)
            ));
            let mut changed = original;
            changed["states"][1]["values"]["s"] = json!({"set": []});
            assert!(matches!(
                model.validate(&TraceDoc::from_json(&changed)?).validation,
                Validation::Invalid(_)
            ));
        }
    }
    Ok(())
}

#[test]
fn sequence_finiteness_uses_original_range_methods_and_preserves_alias_demand()
-> Result<(), Box<dyn std::error::Error>> {
    for compat_tlc in [false, true] {
        for name in [
            "SeqProductFiniteEmpty",
            "SeqProductFiniteSkipRaw",
            "SeqProductFiniteSubset",
            "SeqProductFiniteNestedInfinite",
        ] {
            let request = request(name, compat_tlc);
            let reference = check_file(&request)?;
            // Under --compat=tlc only the retired reference engine ran
            // SeqProductFiniteSkipRaw (#791, #910); Core refuses it below.
            if !(compat_tlc && name == "SeqProductFiniteSkipRaw") {
                assert_eq!(reference.verdict(), "success");
            }
            if name == "SeqProductFiniteEmpty" {
                // Independent pinned TLC review for #780: SUCCESS 2193/0,
                // one distinct state, two generated and depth one.
                let doc = reference.to_json();
                assert_eq!(doc["tlc"]["code"], 2193);
                assert_eq!(doc["statistics"]["distinct"], 1);
                assert_eq!(doc["statistics"]["generated"], 2);
                assert_eq!(doc["statistics"]["depth"], 1);
            }
            for switches in ["", "-fold", "-memo", "-hashcons", "-symbolic-member"] {
                let core = check_file_core_opts(&request, switches)?;
                if compat_tlc && name == "SeqProductFiniteSkipRaw" {
                    assert_eq!(core.verdict(), "unsupported");
                    continue;
                }
                agreed::check_eq(
                    AGREED,
                    "sequence_finiteness_uses_original_range_methods_and_preserves_alias_demand/0",
                    &(facts(&core)),
                    &(facts(&reference)),
                );
            }
        }
        for name in ["SeqProductFiniteMalformed", "SeqProductFiniteDemandRaw"] {
            let request = request(name, compat_tlc);
            let reference = check_file(&request)?;
            let canonical = !compat_tlc && name == "SeqProductFiniteDemandRaw";
            // The retired reference engine reported TLC's evaluation error for
            // the others (#791, #910); Core refuses them by name, checked below.
            // The default profile demands `Cardinality({0, TRUE})`, which TLA+
            // leaves open (ADR 0172, owner ruling 1).
            assert_eq!(
                reference.verdict(),
                if canonical {
                    "evaluation-error"
                } else {
                    "unsupported"
                }
            );
            for switches in ["", "-fold,-memo,-hashcons,-symbolic-member"] {
                let core = check_file_core_opts(&request, switches)?;
                let doc = core.to_json();
                if canonical {
                    assert_eq!(facts(&core), facts(&reference), "{switches}");
                    assert!(
                        doc["message"]
                            .as_str()
                            .is_some_and(|message| message.contains("unspecified-value: ")),
                        "{doc}"
                    );
                    continue;
                }
                assert_eq!(doc["verdict"], "unsupported", "{name}: {doc}");
                let expected = if name == "SeqProductFiniteMalformed" {
                    "unproved factor shape or size"
                } else {
                    "set of values of different shapes"
                };
                assert!(
                    doc["message"]
                        .as_str()
                        .is_some_and(|message| message.contains(expected)),
                    "{name}: {doc}"
                );
            }
        }
        let request = request("SeqProductFiniteUnknownWrapper", compat_tlc);
        let reference = check_file(&request)?;
        assert_eq!(reference.verdict(), "success");
        for switches in ["", "-fold,-memo,-hashcons,-symbolic-member"] {
            agreed::check_eq(
                AGREED,
                "sequence_finiteness_uses_original_range_methods_and_preserves_alias_demand/2",
                &(facts(&check_file_core_opts(&request, switches)?)),
                &(facts(&reference)),
            );
        }
    }
    Ok(())
}

#[test]
fn negating_empty_range_finiteness_cannot_report_a_false_holds()
-> Result<(), Box<dyn std::error::Error>> {
    for compat_tlc in [false, true] {
        for name in [
            "SeqProductFiniteEmptyNegated",
            "SeqProductFiniteUnionNegated",
        ] {
            let request = request(name, compat_tlc);
            let reference = check_file(&request)?;
            assert_eq!(reference.verdict(), "invariant-violation");
            let model = SpecModel::load(
                &request.file,
                &request.file.with_extension("cfg"),
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 0)),
                    ..Default::default()
                },
            )?;
            for workers in [1, 4] {
                let request = CheckRequest {
                    workers: Some(workers),
                    ..request.clone()
                };
                for switches in ["", "-fold,-memo,-hashcons,-symbolic-member"] {
                    let core = check_file_core_opts(&request, switches)?;
                    agreed::check_eq(
                        AGREED,
                        "negating_empty_range_finiteness_cannot_report_a_false_holds/0",
                        &(facts(&core)),
                        &(facts(&reference)),
                    );
                    let doc = core.to_json();
                    let word = TraceDoc::from_json(&doc["counterexample"]["trace"])?;
                    assert!(matches!(
                        model.validate(&word).validation,
                        Validation::Valid
                    ));
                    let mut mutation = doc["counterexample"]["trace"].clone();
                    mutation["states"][0]["values"]["x"] = json!(1);
                    let mutation = TraceDoc::from_json(&mutation)?;
                    assert!(matches!(
                        model.validate(&mutation).validation,
                        Validation::Invalid(_)
                    ));
                }
            }
        }
    }
    Ok(())
}
