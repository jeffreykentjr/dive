//! Compiled programs of more than 8,192 decision nodes, against TLC goldens,
//! and the refusal past the limit (#2593).

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden::{Checked, check, golden, number, run};

const CORPUS: &str = "symbolic-compiled-nodes";

#[test]
fn a_program_past_8192_nodes_gives_the_counts_of_tlc() -> Checked {
    let tlc = golden(CORPUS, "SendAck")?;
    assert_eq!(tlc["verdict"], "success");
    for compat_tlc in [false, true] {
        let (status, row) = check(CORPUS, "SendAck", Strategy::compiled(1), compat_tlc)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for (ours, theirs) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            let expected = tlc["counts"][theirs].as_u64();
            assert!(expected.is_some(), "no {theirs} in the golden");
            assert_eq!(number(&row, ours), expected, "{ours}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn a_program_past_8192_nodes_finds_the_deadlock_of_tlc() -> Checked {
    let tlc = golden(CORPUS, "SendForward")?;
    assert_eq!(tlc["verdict"], "deadlock");
    let length = tlc["trace"]["length"].as_u64();
    assert!(length.is_some());
    for compat_tlc in [false, true] {
        let (status, row) = check(CORPUS, "SendForward", Strategy::compiled(1), compat_tlc)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("verdict").and_then(Json::as_str), Some("deadlock"));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        assert_eq!(number(&row, "depth"), length, "{row:?}");
    }
    Ok(())
}

/// The compiled layout puts `a[i]` beside `b[i]`, so comparing `a` with the
/// reverse of `b` needs a large diagram.
const MIRRORED: &str = r"---- MODULE Mirrored ----
EXTENDS Integers
N == 16
VARIABLES a, b
Same == \A i \in 1..N : a[i] = b[N + 1 - i]
TypeOK == a \in [1..N -> BOOLEAN] /\ b \in [1..N -> BOOLEAN]
Init == a = [i \in 1..N |-> FALSE] /\ b = [i \in 1..N |-> FALSE]
Next == \/ Same /\ b' = [b EXCEPT ![1] = ~b[1]] /\ a' = a
        \/ ~Same /\ a' = [a EXCEPT ![N] = ~a[N]] /\ b' = b
====
";

#[test]
fn a_program_past_the_node_limit_is_refused_by_name() -> Checked {
    let folder = std::env::temp_dir().join(format!("dive-compiled-nodes-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let module = folder.join("Mirrored.tla");
    let config = folder.join("Mirrored.cfg");
    std::fs::write(&module, MIRRORED)?;
    std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
    let (status, row) = run(module, config, Strategy::compiled(1), false)?;
    std::fs::remove_dir_all(&folder)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        row.get("reason").and_then(Json::as_str),
        Some("generated decision DAG exceeds 65536 nodes")
    );
    Ok(())
}
