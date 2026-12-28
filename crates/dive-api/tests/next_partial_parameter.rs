//! A `Next` that assigns only some variables, one of them through an operator
//! parameter, ends in TLC's "Successor state is not completely specified".
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use crate::core_final;

use dive_api::ExitConvention;
use dive_runtime::CheckOptions;

#[test]
fn a_variable_left_out_beside_a_parameter_is_reported() {
    for next in [
        "If(p, k) == IF k = 0 THEN p = 2 ELSE p = k\nNext == n = 0 /\\ n' = 1 /\\ If(x', 1)",
        "RECURSIVE A(_, _)\nA(k, p) == IF k = 0 THEN p = 2 ELSE A(k - 1, p)\n\
         Next == n = 0 /\\ n' = 1 /\\ A(2, x')",
    ] {
        // `y` is assigned in the second specification only.
        for (rest, exit) in [("", 75), (" /\\ y' = y", 0)] {
            let source = format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLES n, x, y\n\
                 Init == n = 0 /\\ x = 0 /\\ y = 0\n{next}{rest}\n====\n"
            );
            for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
                let report = core_final::run(
                    &source,
                    "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                    &options,
                );
                let json = report.to_json();
                let code = report.exit_code_for(ExitConvention::Tlc);
                assert_eq!(code, exit, "{source}: {json}");
            }
        }
    }
}
