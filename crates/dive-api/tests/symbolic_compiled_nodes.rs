//! Compiled programs of more than 8,192 decision nodes, against TLC goldens,
//! and the refusals past the limits (#2593).

use dive_api::symbolic::{Json, Row, Status, Strategy};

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
/// reverse of `b` needs a large diagram. Four states are reachable.
fn mirrored(pairs: u32) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Integers
N == {pairs}
VARIABLES a, b
Same == \A i \in 1..N : a[i] = b[N + 1 - i]
TypeOK == a \in [1..N -> BOOLEAN] /\ b \in [1..N -> BOOLEAN]
Init == a = [i \in 1..N |-> FALSE] /\ b = [i \in 1..N |-> FALSE]
Next == \/ Same /\ b' = [b EXCEPT ![1] = ~b[1]] /\ a' = a
        \/ ~Same /\ a' = [a EXCEPT ![N] = ~a[N]] /\ b' = b
====
"
    )
}

/// Every state steps to each of the `side * side` states, by its own update.
fn jumps(side: u32) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, y
TypeOK == x \in 1..{side} /\ y \in 1..{side}
Init == x = 1 /\ y = 1
Next == \E i, j \in 1..{side} : x' = i /\ y' = j
====
"
    )
}

fn compiled(name: &str, text: &str) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-compiled-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let module = folder.join("Model.tla");
    let config = folder.join("Model.cfg");
    std::fs::write(&module, text)?;
    std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
    let answer = run(module, config, Strategy::compiled(1), false)?;
    std::fs::remove_dir_all(&folder)?;
    Ok(answer)
}

#[test]
fn a_large_program_counts_every_state_and_step() -> Checked {
    for (name, text, distinct, generated, depth) in [
        ("nodes", mirrored(16), 4, 5, 4),
        // More than 512 updates, one per successor.
        ("updates", jumps(23), 529, 1 + 529 * 529, 2),
    ] {
        let (status, row) = compiled(name, &text)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        for (field, expected) in [
            ("distinct", distinct),
            ("generated", generated),
            ("depth", depth),
        ] {
            assert_eq!(
                number(&row, field),
                Some(expected),
                "{name} {field}: {row:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn a_program_past_a_limit_is_refused_by_name() -> Checked {
    for (name, text, reason) in [
        (
            "past-nodes",
            mirrored(20),
            "compiled decision diagrams exceed 1048576 nodes",
        ),
        (
            "past-updates",
            jumps(129),
            "compiled search exceeds 16384 action witnesses",
        ),
    ] {
        let (status, row) = compiled(name, &text)?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        assert_eq!(row.get("reason").and_then(Json::as_str), Some(reason));
    }
    Ok(())
}
