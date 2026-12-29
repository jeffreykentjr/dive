//! Assignments, reads and `UNCHANGED` of an operator parameter or `LET` value.

use crate::symbolic_golden;

use dive_api::symbolic::Status;
use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-parameter-primes";
const MODELS: &[&str] = &[
    "Channels",
    "ChannelsFull",
    "Primes",
    "PrimesStale",
    "Shapes/Product",
    "Shapes/ProductArgument",
    "Shapes/Nested",
    "Shapes/Shadowed",
    "Shapes/Mixed",
    "Shapes/Pair",
    "Shapes/Swapped",
    "Shapes/Passed",
    "Shapes/PassedPrime",
    "Shapes/Captured",
    "Shapes/InstanceVariable",
];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

/// An instance with a parameter is not read through: refused, not answered.
#[test]
fn a_prime_through_an_instance_parameter_is_refused() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLES x, y\n\
        I(v) == INSTANCE Later\nInit == x = 0 /\\ y = 0\n\
        Next == x' = (x + 1) % 2 /\\ y' = I(x * 1)!Next\n\
        TypeOK == x \\in 0..1 /\\ y \\in 0..1\nApart == ~(x = 1 /\\ y = 1)\n====\n";
    let other = "---- MODULE Later ----\nVARIABLE v\nNext == v'\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Apart\nCHECK_DEADLOCK FALSE\n";
    let name = "parameter-prime-instance";
    let (core, status, row) =
        symbolic_golden::inline_with(name, &[("Later", other)], module, config)?;
    assert_eq!(core["verdict"], "invariant-violation");
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
