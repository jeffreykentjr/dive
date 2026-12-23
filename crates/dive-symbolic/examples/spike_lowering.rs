//! Spike S1: `spike_lowering INPUT.json SMT_OUT.smt2 BOUND` (throwaway).
#![allow(clippy::all, clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::panic, reason = "spike")]

use dive_symbolic::SymbolicInput;
use dive_symbolic::spike::{backend, lower};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let input: SymbolicInput = serde_json::from_slice(&std::fs::read(&args[1]).unwrap()).unwrap();
    let system = match lower::lower(&input) {
        Ok(s) => s,
        Err(e) => return println!("LOWER-FAIL {e}"),
    };
    println!(
        "lowered init={} next={}",
        system.init.len(),
        system.actions[0].branches.len()
    );
    let (verdict, shapes) = match backend::check_bdd(&system) {
        Ok(v) => v,
        Err(e) => return println!("BDD-FAIL {e}"),
    };
    println!(
        "BDD verdict={} distinct={} generated={} depth={} growth_rounds={}",
        verdict.verdict, verdict.distinct, verdict.generated, verdict.depth, verdict.rounds
    );
    let bound: u32 = args[3].parse().unwrap();
    match backend::smt_script(&system, &shapes, bound) {
        Ok((script, labels)) => {
            std::fs::write(&args[2], script).unwrap();
            let names: Vec<String> = labels.iter().map(|(k, n)| format!("{k}:{n}")).collect();
            std::fs::write(format!("{}.labels", args[2]), names.join("\n") + "\n").unwrap();
        }
        Err(e) => println!("SMT-FAIL {e}"),
    }
}
