//! Definitions written out for one instance stay well formed.

use std::collections::BTreeSet;

use dive_ir::{DefScope, SlotKind, lower};
use dive_sema::Options;

/// Each copy of a definition holds its own `LET` values: the slot of the
/// frame names the copied value, whose body reads the variable of that
/// instance, and not the value of the definition it was copied from.
#[test]
fn a_specialized_definition_holds_its_own_let_values() -> Result<(), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-ir-let-slots-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    std::fs::write(
        folder.join("Cell.tla"),
        "---- MODULE Cell ----\nEXTENDS Naturals\nVARIABLE c\n\
         Up == LET next == c + 1 IN c < 3 /\\ c' = next\n\
         Deep(k) == LET twice(x) == LET y == x + c IN y * 2 + k IN c' = twice(1)\n====\n",
    )?;
    std::fs::write(
        folder.join("Two.tla"),
        "---- MODULE Two ----\nVARIABLES a, b\nA == INSTANCE Cell WITH c <- a\n\
         B == INSTANCE Cell WITH c <- b\nNext == (A!Up /\\ B!Up) \\/ (A!Deep(1) /\\ B!Deep(2))\n====\n",
    )?;
    let analysis = dive_sema::analyze_file(&folder.join("Two.tla"), &Options::default())?;
    let ir = lower(&analysis).map_err(|error| format!("{error:?}"))?;
    let ir = ir.with_renamings_resolved();
    let next = ir.def(ir.root_def("Next").ok_or("no Next")?).body;
    let (specialized, _) = ir.with_instances_specialized(
        &[next],
        &[],
        &BTreeSet::default(),
        dive_ir::Unknowns::Apart,
    )?;
    let mut copied = 0;
    for (index, def) in specialized.defs().iter().enumerate() {
        let DefScope::LetValue { parent, slot, .. } = def.scope else {
            continue;
        };
        let holder = &specialized.def(parent).frame[slot.index()];
        assert!(
            matches!(holder.kind, SlotKind::LetValue(held) if held.index() == index),
            "slot of {} in {}: {:?}, not d{index}",
            def.name,
            specialized.def(parent).name,
            holder.kind
        );
        copied += usize::from(index >= ir.defs().len());
    }
    assert_eq!(copied, 4, "`next` and `y`, each for A and for B");
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}
