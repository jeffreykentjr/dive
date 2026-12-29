//! A recursion that passes through an `INSTANCE`: the configuration replaces
//! an operator of the instantiated module by one that calls the instance.
//!
//! Every model was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0. A model that succeeds has a twin that does not.

use dive_api::symbolic::{Json, Status};

use crate::symbolic_golden::{self, Checked, number};

const VALUE: &str = "Op(n) == (n + y) % 6\nGet(n) == Op(n)\nRead(n) == (Op(n) + y) % 6";
const ACTION: &str = "Op(n) == y' = n\nGet(n) == Op(n)";
/// An instance of `In` that binds `y` to an expression of its own `y`.
const MIDDLE: &str = "---- MODULE Middle ----\nEXTENDS Naturals\nVARIABLE y\n\
                      J == INSTANCE In WITH y <- (y + 1) % 6\nRead(n) == J!Read(n)\n====\n";

struct Case {
    name: &'static str,
    inner: &'static str,
    instance: &'static str,
    replacement: &'static str,
    next: &'static str,
    /// An invariant that holds and one that does not.
    invariants: [&'static str; 2],
    /// TLC's generated and distinct states, for each invariant.
    counts: [(u64, u64); 2],
}

const CASES: &[Case] = &[
    Case {
        name: "variable",
        inner: VALUE,
        instance: "In WITH y <- x",
        replacement: "IF n = 0 THEN 3 ELSE (I!Get(n - 1) + 3) % 6",
        next: "x' = I!Get(2)",
        invariants: ["x # 4", "x # 3"],
        counts: [(3, 2), (2, 2)],
    },
    Case {
        name: "expression",
        inner: VALUE,
        instance: "In WITH y <- (x + 1) % 6",
        replacement: "IF n = 0 THEN 1 ELSE (I!Read(n - 1) + 1) % 6",
        next: "x' = I!Read(1)",
        invariants: ["x # 1", "x # 4"],
        counts: [(3, 2), (2, 2)],
    },
    Case {
        name: "constant",
        inner: VALUE,
        instance: "In WITH y <- 1",
        replacement: "IF n = 0 THEN 3 ELSE (I!Read(n - 1) + 3) % 6",
        next: "x' = I!Read(1)",
        invariants: ["x # 3", "x # 2"],
        counts: [(3, 2), (2, 2)],
    },
    Case {
        name: "nested",
        inner: VALUE,
        instance: "Middle WITH y <- x",
        replacement: "IF n = 0 THEN 1 ELSE (I!Read(n - 1) + 1) % 6",
        next: "x' = I!Read(1)",
        invariants: ["x < 6", "x = 0"],
        counts: [(3, 2), (2, 2)],
    },
    Case {
        name: "local-names",
        inner: VALUE,
        instance: "In WITH y <- [i \\in 0..5 |-> (i + x) % 6][1]",
        replacement: "IF n = 0 THEN 1 ELSE (I!Read(n - 1) + 1) % 6",
        next: "x' = I!Read(1)",
        invariants: ["x # 1", "x # 4"],
        counts: [(3, 2), (2, 2)],
    },
    Case {
        name: "action",
        inner: ACTION,
        instance: "In WITH y <- x",
        replacement: "x' = n \\/ (n > 0 /\\ I!Get(n - 1))",
        next: "I!Get(2)",
        invariants: ["x < 3", "x < 2"],
        counts: [(10, 3), (2, 2)],
    },
];

#[test]
fn a_recursion_through_an_instance_matches_tlc() -> Checked {
    let config = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK Inv\n\
                  CONSTANT Op <- [In] B\n";
    for case in CASES {
        let inner = format!(
            "---- MODULE In ----\nEXTENDS Naturals\nVARIABLE y\n{}\n====\n",
            case.inner
        );
        let others = [("In", inner.as_str()), ("Middle", MIDDLE)];
        let others = &others[..if case.name == "nested" { 2 } else { 1 }];
        for (index, invariant) in case.invariants.iter().enumerate() {
            let name = format!("instance-replacement-{}-{index}", case.name);
            let module = format!(
                "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\n\
                 I == INSTANCE {}\nB(n) == {}\nTypeOK == x \\in 0..5\nInit == x = 0\n\
                 Next == {}\nInv == {invariant}\n====\n",
                case.instance, case.replacement, case.next
            );
            let (core, status, row) = symbolic_golden::inline_with(&name, others, &module, config)?;
            let (generated, distinct) = case.counts[index];
            assert_eq!(
                core["statistics"]["generated"], generated,
                "{name}: {core:#}"
            );
            assert_eq!(core["statistics"]["distinct"], distinct, "{name}: {core:#}");
            if index == 0 {
                assert_eq!(core["verdict"], "success", "{name}: {core:#}");
                assert_eq!(status, Status::Success, "{name}: {row:?}");
                assert_eq!(number(&row, "generated"), Some(generated), "{name}");
                assert_eq!(number(&row, "distinct"), Some(distinct), "{name}");
                continue;
            }
            assert_eq!(core["verdict"], "invariant-violation", "{name}: {core:#}");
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

/// `Middle` binds `y` to an expression of the `y` around it, and `B` to a `B`
/// inside those bindings, so no two calls have the same. TLC succeeds.
#[test]
fn a_recursion_that_binds_something_else_at_each_call_is_refused_by_name() -> Checked {
    let inner = "---- MODULE In ----\nEXTENDS Naturals\nVARIABLE y\nCONSTANT H(_)\n\
                 Get(n) == H(n) % 6\n====\n";
    let middle = "---- MODULE Middle ----\nEXTENDS Naturals\nVARIABLE y\nCONSTANT H(_)\n\
                  J == INSTANCE In WITH y <- (y + 1) % 6, H <- H\nGet(n) == J!Get(n)\n====\n";
    let module = "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\nRECURSIVE B(_)\n\
                  I == INSTANCE Middle WITH y <- x, H <- B\n\
                  B(n) == IF n < 2 THEN n ELSE (I!Get(n - 1) + 1) % 6\nTypeOK == x \\in 0..5\n\
                  Init == x = 0\nNext == x' = I!Get(3)\n====\n";
    let config = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\n";
    let (core, status, row) = symbolic_golden::inline_with(
        "instance-replacement-changing",
        &[("In", inner), ("Middle", middle)],
        module,
        config,
    )?;
    assert_eq!(core["verdict"], "unsupported", "{core:#}");
    assert!(
        core.to_string()
            .contains("a recursion of B through an INSTANCE"),
        "{core:#}"
    );
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}

/// TLC overflows its stack.
#[test]
fn a_recursion_through_an_instance_that_does_not_end_is_refused() -> Checked {
    let inner = "---- MODULE In ----\nEXTENDS Naturals\nVARIABLE y\nOp(n) == (n + y) % 6\n\
                 Get(n) == Op(n)\n====\n";
    let module = "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\n\
                  I == INSTANCE In WITH y <- x\nB(n) == I!Get(n + 1)\nTypeOK == x \\in 0..5\n\
                  Init == x = 0\nNext == x' = I!Get(1)\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTANT Op <- [In] B\n";
    let (core, status, row) = symbolic_golden::inline_with(
        "instance-replacement-endless",
        &[("In", inner)],
        module,
        config,
    )?;
    assert_eq!(core["verdict"], "unsupported", "{core:#}");
    assert!(core.to_string().contains("depth limit"), "{core:#}");
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}

/// The instance is in a `LET` of the replacement, so the body of `L!Op` holds
/// `L!Op`. TLC reports the violation.
#[test]
fn a_recursion_through_an_instance_in_a_let_is_refused_by_name() -> Checked {
    let inner = "---- MODULE In ----\nEXTENDS Naturals\nCONSTANT y\nOp(n) == (n + y) % 6\n\
                 Get(n) == (Op(n) + y) % 6\n====\n";
    let module = "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\n\
                  B(n) == IF n = 0 THEN 0 ELSE LET L == INSTANCE In WITH y <- n\n\
                  \x20                            IN (L!Get(n - 1) + 3) % 6\n\
                  I == INSTANCE In WITH y <- x\nInv == x <= I!Get(3)\n\
                  Init == x = 0\nNext == x' = (x + 1) % 6\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Op <- [In] B\n";
    let (core, status, row) =
        symbolic_golden::inline_with("instance-replacement-let", &[("In", inner)], module, config)?;
    assert_eq!(core["verdict"], "unsupported", "{core:#}");
    assert!(
        core.to_string()
            .contains("a recursion of B through an INSTANCE"),
        "{core:#}"
    );
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
