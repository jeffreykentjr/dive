//! `EXCEPT` on a function with a key that may or may not be in its domain
//! (#2136). The harness cannot classify TLC's error here, so Core is the
//! comparison.

use dive_api::symbolic::Status;

use crate::symbolic_golden::{self, Checked};

fn module(inv: &str) -> String {
    format!(
        "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in 0..1\n\
         Init == x = 0\nNext == x' = 1 - x\nF == [i \\in 1..2 |-> x]\n\
         S == [s \\in {{\"a\", \"b\"}} |-> x]\nInv == {inv}\n====\n"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";

#[test]
fn a_key_of_another_kind_is_never_success() -> Checked {
    for (name, inv) in [
        ("string-on-integers", "[F EXCEPT ![\"a\"] = 2] = F"),
        ("boolean-on-integers", "[F EXCEPT ![TRUE] = 2] = F"),
        ("integer-on-strings", "[S EXCEPT ![1] = 2] = S"),
        (
            "string-of-one-character-tuple",
            "[S EXCEPT ![<<\"a\">>] = 2] = S",
        ),
        (
            "state-dependent",
            "[F EXCEPT ![IF x = 0 THEN 1 ELSE \"a\"] = x] = F",
        ),
    ] {
        let (core, status, row) = symbolic_golden::inline(name, &module(inv), CONFIG)?;
        assert_ne!(core["verdict"], "success", "{name}: {core}");
        if name == "state-dependent" {
            symbolic_golden::evaluation(status, &row, 76, true);
        } else {
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn a_key_outside_the_domain_leaves_the_function() -> Checked {
    for (name, inv) in [
        ("integer-past-the-end", "[F EXCEPT ![3] = 2] = F"),
        ("string-not-a-member", "[S EXCEPT ![\"c\"] = 2] = S"),
        ("longer-tuple-on-strings", "[S EXCEPT ![<<1, 2>>] = 2] = S"),
        (
            "unreached",
            "IF x = 5 THEN [F EXCEPT ![\"a\"] = 2] = F ELSE TRUE",
        ),
    ] {
        let (core, status, row) = symbolic_golden::inline(name, &module(inv), CONFIG)?;
        assert_eq!(core["verdict"], "success", "{name}: {core}");
        assert_eq!(status, Status::Success, "{name}: {row:?}");
    }
    Ok(())
}
