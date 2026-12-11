//! `-<digits>` in a cfg value: the TLA+ integer in dive's default profile
//! (D-052), TLC's model value `-` and a rejected file with `--compat=tlc`.

use dive_config::{Code, ConfigValue, ConstantEntry, Options, parse_with};

/// The value of the first constant, or the error code.
fn first(source: &str, options: Options) -> Result<ConfigValue, (Code, Option<u16>)> {
    let parsed = parse_with(source, options);
    if let Some(error) = parsed.error() {
        return Err((error.code, error.tlc.as_ref().map(|tlc| tlc.code)));
    }
    match parsed.config().and_then(|cfg| cfg.constants.first()) {
        Some(ConstantEntry::Assignment { value, .. }) => Ok(value.value.clone()),
        _ => Err((Code::MissingValue, None)),
    }
}

/// Spans aside, a set's values.
fn elements(value: &ConfigValue) -> Option<Vec<ConfigValue>> {
    match value {
        ConfigValue::Set(items) => Some(items.iter().map(|item| item.value.clone()).collect()),
        _ => None,
    }
}

#[test]
fn the_default_profile_reads_negative_integers() {
    let dive = Options::dive();
    assert_eq!(
        first("CONSTANT N = -1\nINIT Init\n", dive),
        Ok(ConfigValue::Int(-1))
    );
    assert_eq!(
        first("CONSTANT N = -2147483648\n", dive),
        Ok(ConfigValue::Int(i32::MIN))
    );
    let value = first("CONSTANT S = {-1, 0, -7}\n", dive).map(|v| elements(&v));
    assert_eq!(
        value,
        Ok(Some(vec![
            ConfigValue::Int(-1),
            ConfigValue::Int(0),
            ConfigValue::Int(-7)
        ]))
    );
    // Below the 32-bit range, the exact integer (tests/wide.rs).
    assert_eq!(
        first("CONSTANT N = -2147483649\n", dive),
        Ok(ConfigValue::BigInt((-2_147_483_649_i64).into()))
    );
    // A lone `-` is still a model value, so `- 1` and `-x` read as before.
    assert_eq!(
        first("CONSTANT N = - 1\nINIT Init\n", dive),
        Err((Code::ExpectedAssignment, Some(5006)))
    );
    assert_eq!(
        first("CONSTANT N = -\n", dive),
        Ok(ConfigValue::ModelValue("-".to_owned()))
    );
}

#[test]
fn the_tlc_profile_rejects_them_as_tlc_does() {
    let tlc = Options::tlc();
    for source in ["CONSTANT N = -1\nINIT Init\n", "CONSTANT S = {-1}\n"] {
        let error = first(source, tlc).err().map(|(_, tlc)| tlc);
        assert_eq!(error, Some(Some(5006)), "{source}");
    }
    assert_eq!(
        dive_config::parse("CONSTANT N = -1\n"),
        parse_with("CONSTANT N = -1\n", tlc)
    );
}
