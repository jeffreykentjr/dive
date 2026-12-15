//! Narrow D-062 registrations cannot authorize different models, profiles,
//! verdicts or any difference beyond the pinned class pair.
//!
//! Under the default profile the receiver-provenance controls stop with
//! `unspecified-value` (ADR 0172): TLC's evaluation-error verdict, exit and
//! counts, with Core's general class 2103 where TLC reports 2147. Each
//! registration excuses exactly that pair.

use dive_conformance::compare::{CompareContext, FieldDiff, diff_results};
use dive_conformance::divergence::{ObservedComparison, Profile, Registry};
use dive_conformance::tlc::result::{OracleResult, Verdict};
use serde_json::{Value, json};
use std::path::Path;

type TestResult = Result<(), Box<dyn std::error::Error>>;

const CASES: &[&str] = &[
    "InitGeneration",
    "InitialLiteral",
    "InitialStateLeft",
    "InitialStateRight",
    "InitialTupleNested",
    "InstanceTuple",
    "Issue620",
    "LetTuple",
    "NextLiteral",
    "RecordLiteral",
];

/// The golden, and the same result with Core's general class.
fn results(name: &str) -> Result<(String, OracleResult, OracleResult), Box<dyn std::error::Error>> {
    let model = format!("specifications/{name}/{name}.cfg");
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/golden/tlc-2026.10.06.014338/comparison-receiver-primary")
        .join(format!("{model}.json"));
    let golden: Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    let expected: OracleResult = serde_json::from_value(golden["result"].clone())?;
    assert_eq!(expected.verdict, Verdict::EvaluationError);
    assert_eq!(
        expected.error_class.as_deref(),
        Some("TLC_FINGERPRINT_EXCEPTION")
    );
    let mut actual = expected.clone();
    actual.error_class = Some("TLC_NESTED_EXPRESSION".into());
    actual.verdict_code = Some(2103);
    actual.error_codes = vec![2103];
    Ok((model, expected, actual))
}

fn context(workers: u32) -> CompareContext {
    CompareContext {
        workers,
        counts_comparable: true,
    }
}

#[test]
fn only_the_class_pair_is_excused_and_only_by_default() -> TestResult {
    let registry = Registry::parse(include_str!(
        "../../../conformance/expected-divergences.toml"
    ))?;
    for name in CASES {
        let (model, expected, actual) = results(name)?;
        for workers in [1, 4] {
            let diffs = diff_results(&expected, &actual, context(workers));
            assert_eq!(
                diffs.iter().map(|d| d.field.as_str()).collect::<Vec<_>>(),
                ["error_class"],
                "{model}"
            );
            let comparison = ObservedComparison {
                expected: &expected,
                actual: &actual,
                context: context(workers),
                differences: &diffs,
            };
            let entry = registry
                .excuse_compared(Some(&Profile::Dive), &[], &model, comparison)
                .ok_or_else(|| format!("missing D-062 registration for {model}"))?;
            assert_eq!(
                entry.id,
                format!("d062-unspecified-{}", name.to_lowercase())
            );
            assert_eq!(entry.pattern, model);
            assert!(entry.exit_code_pair.is_none() && entry.generated_count_pair.is_none());
            assert_eq!(entry.fields, Vec::<String>::new());
            for profile in [
                None,
                Some(Profile::Tlc),
                Some(Profile::TlcWithOverrides(vec![])),
            ] {
                assert!(
                    registry
                        .excuse_compared(profile.as_ref(), &[], &model, comparison)
                        .is_none()
                );
            }
            assert!(
                registry
                    .excuse_compared(
                        Some(&Profile::Dive),
                        &[],
                        &format!("{model}.other"),
                        comparison
                    )
                    .is_none()
            );
        }
    }
    Ok(())
}

#[test]
fn other_differences_verdicts_and_invalid_words_are_never_excused() -> TestResult {
    let registry = Registry::parse(include_str!(
        "../../../conformance/expected-divergences.toml"
    ))?;
    for name in CASES {
        let (model, expected, actual) = results(name)?;
        let diffs = diff_results(&expected, &actual, context(1));
        for field in [
            "exit_code",
            "counts.distinct_states",
            "counts.states_generated",
            "counts.depth",
            "trace.length",
            "trace.invalid",
            "trace.validated",
            "violated_property",
        ] {
            let mut changed = diffs.clone();
            changed.push(FieldDiff {
                field: field.into(),
                expected: json!(1),
                actual: json!(999),
            });
            assert!(
                registry
                    .excuse_compared(
                        Some(&Profile::Dive),
                        &[],
                        &model,
                        ObservedComparison {
                            expected: &expected,
                            actual: &actual,
                            context: context(1),
                            differences: &changed,
                        }
                    )
                    .is_none(),
                "{model}: {field}"
            );
        }
        let mut other_class = actual.clone();
        other_class.error_class = Some("GENERAL".into());
        let other_diffs = diff_results(&expected, &other_class, context(1));
        assert!(
            registry
                .excuse_compared(
                    Some(&Profile::Dive),
                    &[],
                    &model,
                    ObservedComparison {
                        expected: &expected,
                        actual: &other_class,
                        context: context(1),
                        differences: &other_diffs,
                    }
                )
                .is_none(),
            "{model}: another class"
        );
        let mut success = actual.clone();
        success.verdict = Verdict::Success;
        assert!(
            registry
                .excuse_compared(
                    Some(&Profile::Dive),
                    &[],
                    &model,
                    ObservedComparison {
                        expected: &expected,
                        actual: &success,
                        context: context(1),
                        differences: &diffs,
                    }
                )
                .is_none()
        );
    }
    Ok(())
}
