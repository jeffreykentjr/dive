//! Wide cfg integers in the config JSON (D-052): JSON numbers up to 2^53 in
//! magnitude, as in traces, and decimal-digit strings beyond.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::parse_config_source;
use serde_json::{Value, json};

fn constant(value: &str) -> Value {
    let report = parse_config_source("Wide.cfg", &format!("CONSTANT N = {value}\n"));
    assert!(report.accepted(), "{value}");
    report.to_json()["model"]["constants"][0]["value"]["int"].clone()
}

#[test]
fn wide_cfg_integers_are_numbers_up_to_two_to_the_53() {
    assert_eq!(constant("2147483648"), json!(2_147_483_648_i64));
    assert_eq!(constant("-2147483649"), json!(-2_147_483_649_i64));
    assert_eq!(
        constant("9007199254740992"),
        json!(9_007_199_254_740_992_i64)
    );
    assert_eq!(
        constant("-9007199254740992"),
        json!(-9_007_199_254_740_992_i64)
    );
    assert_eq!(constant("9007199254740993"), json!("9007199254740993"));
    assert_eq!(constant("-9007199254740993"), json!("-9007199254740993"));
    assert_eq!(
        constant("123456789012345678901234567890"),
        json!("123456789012345678901234567890")
    );
}
