//! TLC normalizes the temporal properties before it evaluates an `ASSUME` or
//! an initial state, so a tautology (2253, exit 77) is reported before either
//! fails. In the TLC profile, so is a formula TLC cannot handle (D-048). The
//! exit codes are the pinned TLC's.

#![allow(clippy::unwrap_used, reason = "test setup and assertions")]

use std::sync::atomic::{AtomicUsize, Ordering};

use dive_api::ExitConvention::{Native, Tlc};
use dive_api::symbolic::{self, CheckRequest, ExitStatus, Outcome, Strategy};

const TAUTOLOGY: &str = "([]<>Bad) => TRUE";
const HOLDS: &str = "<>(x = 1)";

struct Ended {
    tlc: u8,
    native: u8,
    row: serde_json::Value,
}

/// Checks `property` over `x' = 1 - x` from `x = 0`, beside `premise`.
fn check(property: &str, premise: &str, invariant: &str, compat_tlc: bool) -> Ended {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let folder = std::env::temp_dir().join(format!(
        "dive-symbolic-startup-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&folder).unwrap();
    let module = folder.join("Startup.tla");
    let config = folder.join("Startup.cfg");
    std::fs::write(
        &module,
        format!(
            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n{premise}\n\
             Init == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
             Bad == IF x = 0 THEN 1 \\div 0 = 0 ELSE TRUE\nInv == {invariant}\n\
             P == {property}\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(&config, "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY P\n").unwrap();
    let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
    request.compat_tlc = compat_tlc;
    let mut exit = ExitStatus::default();
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| {
        exit.observe(row);
        rows.push(serde_json::from_str(&row.dumps().unwrap()).unwrap());
    })
    .unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    let Outcome::Done(status) = outcome else {
        unreachable!("{outcome:?}")
    };
    Ended {
        tlc: exit.code(status, Tlc),
        native: exit.code(status, Native),
        row: rows.pop().unwrap(),
    }
}

#[test]
fn a_tautology_comes_before_an_assumption_and_an_initial_state() {
    for (property, premise, invariant) in [
        (TAUTOLOGY, "", "TRUE"),
        (TAUTOLOGY, "ASSUME FALSE", "TRUE"),
        (TAUTOLOGY, "ASSUME 1 \\div 0 = 0", "TRUE"),
        (TAUTOLOGY, "", "x = 1"),
        (TAUTOLOGY, "ASSUME FALSE", "x = 1"),
        ("\\A i \\in {} : <>(x = i)", "ASSUME FALSE", "TRUE"),
    ] {
        for compat in [false, true] {
            let ended = check(property, premise, invariant, compat);
            let at = format!("{property} {premise} {invariant} {compat}: {}", ended.row);
            assert_eq!((ended.tlc, ended.native), (77, 13), "{at}");
            assert_eq!(ended.row["verdict"], "evaluation-error", "{at}");
            assert_eq!(ended.row["tlc_code"], 2253, "{at}");
            assert_eq!(
                ended.row["error_class"], "TLC_LIVE_FORMULA_TAUTOLOGY",
                "{at}"
            );
        }
    }
}

#[test]
fn a_formula_tlc_cannot_handle_ends_only_the_tlc_profile() {
    for (property, code) in [
        ("[]<>(x = 0) <=> []<>(x = 1)", 2213),
        ("<><<Next>>_x", 2214),
    ] {
        let ended = check(property, "ASSUME FALSE", "TRUE", true);
        assert_eq!((ended.tlc, ended.native), (255, 1), "{}", ended.row);
        assert_eq!(ended.row["verdict"], "model-error", "{}", ended.row);
        assert_eq!(ended.row["tlc_code"], code, "{}", ended.row);
        let ended = check(property, "", "TRUE", false);
        assert!([0, 3].contains(&ended.tlc), "{}", ended.row);
    }
}

#[test]
fn other_properties_leave_the_order_as_it_was() {
    for compat in [false, true] {
        for (property, premise, invariant, exit) in [
            (HOLDS, "ASSUME FALSE", "TRUE", 10),
            (HOLDS, "ASSUME FALSE", "x = 1", 10),
            (HOLDS, "", "x = 1", 12),
            (HOLDS, "", "TRUE", 0),
            ("<>(x = 2)", "", "TRUE", 13),
        ] {
            let ended = check(property, premise, invariant, compat);
            assert_eq!(
                ended.tlc, exit,
                "{property} {premise} {invariant} {compat}: {}",
                ended.row
            );
        }
    }
}
