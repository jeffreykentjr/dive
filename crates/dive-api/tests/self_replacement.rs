//! A configured replacement that calls the operator it replaces, under a
//! temporal property (issue #2556).
//!
//! Every model was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0. A model that succeeds has a twin that does not.

use dive_api::symbolic::{Json, Status};

use crate::symbolic_golden::{self, Checked};

/// `Next`, the property, TLC's exit status, and its generated and distinct
/// states.
type Case = (&'static str, &'static str, i32, u64, u64);

const VALUE: &str = "Op(n) == n\nB(n) == IF n = 0 THEN 1 ELSE Op(n - 1)";
const VALUES: &[Case] = &[
    ("x < Op(1) /\\ x' = x + 1", "<>(x = 5)", 13, 2, 2),
    ("x' = Op(x)", "<>(x = 5)", 13, 3, 2),
    ("x' = Op(0) - 1", "<>(x = 5)", 13, 2, 1),
    ("x' = Op(0) - 1", "[]<>(x < Op(2))", 0, 2, 1),
    ("x' = Op(0) - 1", "[]<>(x >= Op(2))", 13, 2, 1),
];

const STATE: &str = "Op(n) == n\nB(n) == IF n = 0 THEN x ELSE Op(n - 1)";
const STATES: &[Case] = &[
    ("x' = Op(2)", "<>(x = Op(1))", 0, 2, 1),
    ("x' = Op(2)", "<>(x # Op(1))", 13, 2, 1),
];

const ACTION: &str = "Op(n) == x' = n\nB(n) == x' = n \\/ (n > 0 /\\ Op(n - 1))";
const ACTIONS: &[Case] = &[
    ("Op(1)", "[]<>(ENABLED <<Op(1)>>_x)", 0, 5, 2),
    ("Op(1)", "<>[](~ENABLED <<Op(1)>>_x)", 13, 5, 2),
    ("Op(1)", "[]<><<Op(1)>>_x", 13, 5, 2),
];

/// The symbolic engine expands a replacement to its depth limit where the
/// argument is a variable.
const SYMBOLIC_REFUSES: &str = "self-replacement-value-1";

#[test]
fn a_temporal_property_under_a_self_referential_replacement_matches_tlc() -> Checked {
    let config = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\nPROPERTY Prop\n\
                  CONSTANT Op <- B\n";
    for (kind, defs, cases) in [
        ("value", VALUE, VALUES),
        ("state", STATE, STATES),
        ("action", ACTION, ACTIONS),
    ] {
        for (index, &(next, property, exit, generated, distinct)) in cases.iter().enumerate() {
            let module = format!(
                "---- MODULE Model ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..5\n\
                 {defs}\nInit == x = 0\nNext == {next}\nProp == {property}\n====\n"
            );
            let name = format!("self-replacement-{kind}-{index}");
            let (core, status, row) = symbolic_golden::inline(&name, &module, config)?;
            assert_eq!(
                core["statistics"]["generated"], generated,
                "{name}: {core:#}"
            );
            assert_eq!(core["statistics"]["distinct"], distinct, "{name}: {core:#}");
            if exit == 0 {
                assert_eq!(core["verdict"], "success", "{name}: {core:#}");
                assert_eq!(status, Status::Success, "{name}: {row:?}");
                continue;
            }
            assert_eq!(core["verdict"], "liveness-violation", "{name}: {core:#}");
            assert_eq!(core["property"], "Prop", "{name}: {core:#}");
            assert_eq!(
                core["counterexample"]["validation"], "valid",
                "{name}: {core:#}"
            );
            if name == SYMBOLIC_REFUSES {
                assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
                continue;
            }
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::Bool(true)),
                "{name}: {row:?}"
            );
        }
    }
    Ok(())
}

/// TLC overflows its stack on a recursion that does not end.
#[test]
fn an_endless_replacement_in_a_property_is_refused_by_name() -> Checked {
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nPROPERTY Prop\nCONSTANT Op <- B\n";
    let module = "---- MODULE Model ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..2\n\
                  Op(n) == n\nB(n) == Op(n + 1)\nInit == x = 0\nNext == x' = (x + 1) % 3\n\
                  Prop == <>(x = Op(1))\n====\n";
    let (core, _, _) = symbolic_golden::inline("self-replacement-endless", module, config)?;
    assert_eq!(core["verdict"], "unsupported", "{core:#}");
    assert!(core.to_string().contains("levels deep"), "{core:#}");
    Ok(())
}

/// `ENABLED` is at state level, so TLC accepts these formulas; it refuses an
/// action in them with error 2214 and exit 255.
#[test]
fn the_tlc_profile_tells_enabled_from_an_action() -> Checked {
    const ENABLED: &str = "ENABLED (x < 3 /\\ x' = x + 1)";
    const TWICE: &str = "RECURSIVE T(_, _)\nT(P(_), n) == IF n = 0 THEN P(0) ELSE T(P, n - 1)";
    let value = format!(
        "R(n) == n\nS(n) == IF n = 0 THEN (IF {ENABLED} THEN 1 ELSE 2) ELSE (R(n - 1) + 1) % 6"
    );
    let own = format!("R(n) == n\nRECURSIVE S(_)\nS(n) == IF n = 0 THEN {ENABLED} ELSE S(n - 1)");
    let operator = format!("R(n) == n\nS(n) == n\nF(n) == x = n + 2\n{TWICE}");
    let action = "R(n) == TRUE\nS(n) == IF n = 0 THEN x' = 1 ELSE R(n - 1)";
    let cases: [(&str, &str, Option<u64>); 10] = [
        (&value, "<>(x = R(1))", Some(0)),
        (&value, "<>(x = R(1) + 9)", Some(13)),
        (&value, "(x = 1) ~> (x = R(2))", Some(0)),
        (&value, "[]<>(x = R(1))", Some(0)),
        (&own, "<>S(1)", Some(0)),
        (&own, "<>[]S(1)", Some(13)),
        (&operator, "<>T(F, 1)", Some(0)),
        (&operator, "<>T(LAMBDA n : x = n + 2, 1)", None),
        (action, "<>R(1)", Some(255)),
        (action, "[]<>R(1)", Some(0)),
    ];
    for (index, (defs, property, exit)) in cases.into_iter().enumerate() {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in 0..4\n{defs}\n\
             Init == x = 0\nNext == x' = (x + 1) % 5\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
             Prop == {property}\n====\n"
        );
        let config = "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n\
                      CONSTANT R <- S\n";
        let name = format!("self-replacement-profile-{index}");
        let (core, status, row) = symbolic_golden::inline_in(&name, &module, config, true)?;
        let expected = match exit {
            Some(0) => "success",
            Some(13) => "liveness-violation",
            Some(_) => {
                assert_eq!(core["tlc"]["code"], 2214, "{name}: {core:#}");
                assert_eq!(
                    symbolic_golden::number(&row, "tlc_code"),
                    Some(2214),
                    "{row:?}"
                );
                continue;
            }
            None => {
                assert!(core.to_string().contains("may be an action"), "{core:#}");
                assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
                "unsupported"
            }
        };
        assert_eq!(core["verdict"], expected, "{name}: {core:#}");
        // The symbolic engine may refuse the operator, but not as an action.
        assert_ne!(
            symbolic_golden::number(&row, "tlc_code"),
            Some(2214),
            "{row:?}"
        );
    }
    Ok(())
}
