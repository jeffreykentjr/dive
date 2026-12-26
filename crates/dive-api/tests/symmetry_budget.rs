//! A `SYMMETRY` group is as large as the run's memory budget holds (#1543).
#![allow(clippy::unwrap_used, reason = "test assertions and temporary fixtures")]

use crate::refused;

use dive_api::{BudgetSetting, CheckRequest, check_file};
use serde_json::Value;

const WORK_LIMIT: &str = "SYMMETRY generator work limit";

/// Checks the owners spec of #1543 with `owners` model values.
fn owners(owners: usize, memory: BudgetSetting<u64>, compat_tlc: bool) -> (Value, u8) {
    let root = std::env::temp_dir().join(format!(
        "dive-symmetry-budget-{}-{owners}-{compat_tlc}",
        std::process::id()
    ));
    std::fs::create_dir_all(&root).unwrap();
    let file = root.join("Owners.tla");
    std::fs::write(
        &file,
        "---- MODULE Owners ----\nEXTENDS TLC\nCONSTANT Owners\nVARIABLE st\n\
         TypeInvariant == st \\in [Owners -> {\"a\", \"b\"}]\n\
         Init == st = [o \\in Owners |-> \"a\"]\n\
         Next == \\E w \\in Owners : st' = [st EXCEPT ![w] = \"b\"]\n\
         Sym == Permutations(Owners)\n====\n",
    )
    .unwrap();
    let values: Vec<String> = (1..=owners).map(|i| format!("o{i}")).collect();
    std::fs::write(
        root.join("Owners.cfg"),
        format!(
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nCONSTANT Owners = {{{}}}\nSYMMETRY Sym\n",
            values.join(",")
        ),
    )
    .unwrap();
    let report = check_file(&CheckRequest {
        config: Some(root.join("Owners.cfg")),
        file,
        workers: Some(1),
        compat_tlc,
        max_memory: memory,
        ..CheckRequest::default()
    })
    .unwrap();
    let out = (report.to_json(), report.exit_code());
    std::fs::remove_dir_all(&root).unwrap();
    out
}

#[test]
fn permutations_of_seven_values_run_and_a_group_past_the_budget_refuses_first() {
    if !crate::alone::alone(
        "symmetry_budget::permutations_of_seven_values_run_and_a_group_past_the_budget_refuses_first",
    )
    .unwrap()
    {
        return;
    }
    let budget = BudgetSetting::Explicit(64 << 20);
    for compat_tlc in [false, true] {
        // 5,040 maps of seven entries fit in 64 MiB.
        let (json, _) = owners(7, budget, compat_tlc);
        assert_eq!(json["verdict"], "success", "{json}");
        assert_eq!(json["statistics"]["distinct"], 8, "{json}");
        // 362,880 maps of nine entries do not, and are never built.
        let (json, exit) = owners(9, budget, compat_tlc);
        refused::assert_refused(&json, exit, WORK_LIMIT);
        // Nor do twelve values' 479,001,600 maps under the default budget.
        let (json, exit) = owners(12, BudgetSetting::Default, compat_tlc);
        refused::assert_refused(&json, exit, WORK_LIMIT);
    }
}
