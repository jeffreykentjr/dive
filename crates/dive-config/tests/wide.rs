//! Decimal cfg integers outside 32 bits: the exact TLA+ integer in dive's
//! default profile (D-052), TLC's rejection with `--compat=tlc`.

use dive_config::{Code, ConfigValue, ConstantEntry, Options, parse_with};
use num_bigint::BigInt;

/// The value of the first constant, or the error code and TLC's class.
fn first(source: &str, options: Options) -> Result<ConfigValue, (Code, Option<(u16, u8)>)> {
    let parsed = parse_with(source, options);
    if let Some(error) = parsed.error() {
        return Err((error.code, error.tlc.map(|tlc| (tlc.code, tlc.exit_code))));
    }
    match parsed.config().and_then(|cfg| cfg.constants.first()) {
        Some(ConstantEntry::Assignment { value, .. }) => Ok(value.value.clone()),
        _ => Err((Code::MissingValue, None)),
    }
}

fn big(text: &str) -> ConfigValue {
    match text.parse::<BigInt>() {
        Ok(i) => ConfigValue::BigInt(i),
        Err(e) => unreachable!("{text}: {e}"),
    }
}

#[test]
fn the_default_profile_reads_integers_of_any_size() {
    let dive = Options::dive();
    for text in [
        "2147483648",
        "9007199254740993",
        "9223372036854775808",
        "18446744073709551616",
        "1000000000000000000000000000000",
        "-2147483649",
        "-9223372036854775809",
    ] {
        assert_eq!(
            first(&format!("CONSTANT N = {text}\n"), dive),
            Ok(big(text)),
            "{text}"
        );
    }
    // The 32-bit range keeps `Int`, so equal integers have one form.
    assert_eq!(
        first("CONSTANT N = 2147483647\n", dive),
        Ok(ConfigValue::Int(i32::MAX))
    );
    assert_eq!(first("CONSTANT N = 007\n", dive), Ok(ConfigValue::Int(7)));
    let set = first("CONSTANT S = {1, 4294967296}\n", dive);
    let Ok(ConfigValue::Set(items)) = set else {
        unreachable!("{set:?}")
    };
    let items: Vec<_> = items.into_iter().map(|item| item.value).collect();
    assert_eq!(items, vec![ConfigValue::Int(1), big("4294967296")]);
}

#[test]
fn only_decimal_numerals_are_wide() {
    let dive = Options::dive();
    // TLC's reader rejects other notations at any size; so does the default.
    for source in [
        "CONSTANT N = \\h10\n",
        "CONSTANT N = \\b111111111111111111111111111111111\n",
    ] {
        assert_eq!(
            first(source, dive),
            Err((Code::BadInteger, Some((1000, 255)))),
            "{source}"
        );
    }
}

#[test]
fn the_tlc_profile_rejects_them_as_tlc_does() {
    let tlc = Options::tlc();
    // Integer.parseInt fails: GENERAL (1000), exit 255.
    assert_eq!(
        first("CONSTANT N = 9007199254740993\n", tlc),
        Err((Code::BadInteger, Some((1000, 255))))
    );
    // `-` is a model value, then 5006 at the next entry, exit 151.
    assert_eq!(
        first("CONSTANT N = -9223372036854775809\nINIT Init\n", tlc).map_err(|(_, t)| t),
        Err(Some((5006, 151)))
    );
    assert_eq!(
        dive_config::parse("CONSTANT N = 9007199254740993\n"),
        parse_with("CONSTANT N = 9007199254740993\n", tlc)
    );
}
