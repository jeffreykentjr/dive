//! `SYMMETRY` of models whose layout is inferred from `Init`.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Row, Status, Strategy};
use symbolic_golden::{Checked, check, golden, number};

const CORPUS: &str = "symbolic-inferred-symmetry";
const CLAIMS: &str = "Claims/Claims";
const BALLOTS: &str = "Ballots/Ballots";

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(
        CORPUS,
        &[
            CLAIMS,
            "Claims/ClaimsAlone",
            BALLOTS,
            "Ballots/BallotsSplit",
        ],
    )
}

#[test]
fn compiled_search_matches_tlc() -> Checked {
    for name in [CLAIMS, BALLOTS] {
        let counts = golden(CORPUS, name)?["counts"].clone();
        let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        for (ours, theirs) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
        ] {
            assert_eq!(number(&row, ours), counts[theirs].as_u64(), "{name} {ours}");
        }
    }
    for name in ["Claims/ClaimsAlone", "Ballots/BallotsSplit"] {
        let (status, row) = check(CORPUS, name, Strategy::compiled(1), false)?;
        assert_eq!(status, Status::Violation, "{name}: {row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }
    Ok(())
}

/// Both strategies refuse a model that singles out one process, whichever
/// one it is: a search that keeps one state of each class could pick the
/// other process and miss what this one does.
fn asymmetric(name: &str, init: &str, step: &str, invariant: &str, reason: &str) -> Checked {
    let mut others = Vec::new();
    for process in ["a", "b"] {
        for (label, strategy) in [
            ("symbolic", Strategy::Symbolic),
            ("compiled", Strategy::compiled(1)),
        ] {
            let module = format!(
                "---- MODULE Model ----\nEXTENDS Integers, TLC\nCONSTANTS P, a, b, none\n\
                 VARIABLES x, owner\nOne == {process}\nInit == {init}\n\
                 Next == \\/ x' = x /\\ \\E p \\in P : owner = none /\\ owner' = p\n        \
                 \\/ {step}\nInv == {invariant}\nSym == Permutations(P)\n====\n"
            );
            let (status, row): (Status, Row) = symbolic_golden::strategy(
                &format!("{name}-{process}-{label}"),
                &module,
                "CONSTANTS\n a = a\n b = b\n none = none\n P = {a, b}\n\
                 INIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
                strategy,
            )?;
            let text = row.get("reason").and_then(Json::as_str).unwrap_or_default();
            if status != Status::Unsupported || !text.contains(reason) {
                others.push(format!("{process} {label}: {status:?} {text}"));
            }
        }
    }
    assert!(others.is_empty(), "{others:#?}");
    Ok(())
}

#[test]
fn an_asymmetric_init_is_refused() -> Checked {
    asymmetric(
        "init",
        "x = 0 /\\ owner = One",
        "UNCHANGED <<x, owner>>",
        "x = 0",
        "asymmetric finite index domain or scalar alphabet",
    )
}

#[test]
fn an_asymmetric_invariant_is_refused() -> Checked {
    asymmetric(
        "invariant",
        "x = 0 /\\ owner \\in P",
        "UNCHANGED <<x, owner>>",
        "owner # One",
        "asymmetric Init, constraint or invariant",
    )
}

/// Only the step of one process leaves the layout.
#[test]
fn an_asymmetric_step_out_of_the_layout_is_refused() -> Checked {
    asymmetric(
        "escape",
        "x = 0 /\\ owner = none",
        "owner' = owner /\\ x' = IF owner = One THEN 5 ELSE x",
        "x = 0",
        "asymmetric assignment outside finite layout",
    )
}

/// Every process can take the free slot, but one of them in more ways: TLC
/// counts all these steps, so the number of steps generated is not
/// symmetric.
#[test]
fn an_asymmetric_number_of_steps_is_refused() -> Checked {
    let step = "x' = x /\\ owner = none /\\ owner' = One";
    // Both sides of the disjunction hold: `\A` gives the step twice at once.
    let repeated = format!(
        "(\\A i \\in {{1}} : owner = none \\/ none = owner) /\\ {step}\n        \
         \\/ \\E q \\in P : q # One /\\ x' = x /\\ owner = none /\\ owner' = q"
    );
    for (name, step) in [("twice", step), ("repeated", &repeated)] {
        asymmetric(
            name,
            "x = 0 /\\ owner = none",
            step,
            "x = 0",
            "asymmetric action witnesses",
        )?;
    }
    Ok(())
}

/// The owner flips `x` through one step or the other, depending on who it is.
/// A permutation takes neither guard to a guard of the model, but every
/// state keeps its one step.
#[test]
fn a_step_split_between_processes_is_symmetric() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Integers, TLC\nCONSTANTS P, a, b, c, none\n\
                  VARIABLES x, owner\nInit == x = 0 /\\ owner = none\n\
                  Next == \\/ owner = none /\\ x' = x /\\ \\E p \\in P : owner' = p\n        \
                  \\/ owner = a /\\ x' = 1 - x /\\ owner' = owner\n        \
                  \\/ owner \\in {b, c} /\\ x' = 1 - x /\\ owner' = owner\n\
                  Inv == x < 2\nSym == Permutations(P)\n====\n";
    let cfg = "CONSTANTS\n a = a\n b = b\n c = c\n none = none\n P = {a, b, c}\nINIT Init\nNEXT Next\n\
               INVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    for (label, strategy) in [
        ("symbolic", Strategy::Symbolic),
        ("compiled", Strategy::compiled(1)),
    ] {
        let name = format!("split-{label}");
        let (status, row) = symbolic_golden::strategy(&name, module, cfg, strategy)?;
        assert_eq!(status, Status::Success, "{label}: {row:?}");
        // The start, then an owner with either `x`. The first state has three
        // steps, the others one.
        assert_eq!(number(&row, "distinct"), Some(3), "{label}");
        assert_eq!(number(&row, "generated"), Some(6), "{label}");
    }
    Ok(())
}

/// `Done` reads the one process that has `f[p] = 1`. Where there are more,
/// its guard is false and `CHOOSE` takes one of them, which a permutation
/// does not keep.
#[test]
fn an_effect_is_compared_where_its_guard_holds() -> Checked {
    let cfg = |invariant: &str| {
        format!(
            "CONSTANTS\n a = a\n b = b\n c = c\n P = {{a, b, c}}\nINIT Init\nNEXT Next\n\
             INVARIANT {invariant}\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n"
        )
    };
    let module = "---- MODULE Model ----\nEXTENDS Integers, FiniteSets, TLC\n\
                  CONSTANTS P, a, b, c\nVARIABLE f\nInit == f = [p \\in P |-> 0]\n\
                  One == CHOOSE p \\in P : f[p] = 1\n\
                  Start == \\E p \\in P : f[p] = 0 /\\ f' = [f EXCEPT ![p] = 1]\n\
                  Done == Cardinality({p \\in P : f[p] = 1}) = 1 /\\ f' = [f EXCEPT ![One] = 2]\n\
                  Next == Start \\/ Done\nTypeOK == f \\in [P -> 0..2]\n\
                  Some == \\E p \\in P : f[p] < 2\nSym == Permutations(P)\n====\n";
    for (label, strategy) in [
        ("symbolic", Strategy::Symbolic),
        ("compiled", Strategy::compiled(1)),
    ] {
        let name = format!("chosen-{label}");
        let (status, row) =
            symbolic_golden::strategy(&name, module, &cfg("TypeOK"), strategy.clone())?;
        assert_eq!(status, Status::Success, "{label}: {row:?}");
        // TLC's counts.
        assert_eq!(number(&row, "distinct"), Some(10), "{label}");
        assert_eq!(number(&row, "generated"), Some(14), "{label}");
        let name = format!("chosen-broken-{label}");
        let (status, row) = symbolic_golden::strategy(&name, module, &cfg("Some"), strategy)?;
        assert_eq!(status, Status::Violation, "{label}: {row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }
    Ok(())
}

/// Two steps with one guard lead to the same state and differ only where the
/// guard is false. Each has its own partner, so both are counted, as in TLC.
#[test]
fn two_steps_with_one_effect_are_both_counted() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Integers, FiniteSets, TLC\n\
                  CONSTANTS P, a, b, c\nVARIABLE f\nInit == f = [p \\in P |-> 0]\n\
                  One == CHOOSE p \\in P : f[p] = 1\n\
                  Other == CHOOSE p \\in P : f[p] = 1 \\/ (f[p] = 0 /\\ \\A q \\in P : f[q] # 1)\n\
                  Alone == Cardinality({p \\in P : f[p] = 1}) = 1\n\
                  Start == \\E p \\in P : f[p] = 0 /\\ f' = [f EXCEPT ![p] = 1]\n\
                  Next == \\/ Start\n        \\/ Alone /\\ f' = [f EXCEPT ![One] = 2]\n        \
                  \\/ Alone /\\ f' = [f EXCEPT ![Other] = 2]\n\
                  TypeOK == f \\in [P -> 0..2]\nSym == Permutations(P)\n====\n";
    let cfg = "CONSTANTS\n a = a\n b = b\n c = c\n P = {a, b, c}\nINIT Init\nNEXT Next\n\
               INVARIANT TypeOK\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    for (label, strategy) in [
        ("symbolic", Strategy::Symbolic),
        ("compiled", Strategy::compiled(1)),
    ] {
        let name = format!("both-{label}");
        let (status, row) = symbolic_golden::strategy(&name, module, cfg, strategy)?;
        assert_eq!(status, Status::Success, "{label}: {row:?}");
        // TLC's counts: one more step than above from each of the three
        // classes with one process at 1.
        assert_eq!(number(&row, "distinct"), Some(10), "{label}");
        assert_eq!(number(&row, "generated"), Some(17), "{label}");
    }
    Ok(())
}

/// The guard is symmetric and the effect is not, or the other way around.
#[test]
fn an_asymmetric_step_inside_the_layout_is_refused() -> Checked {
    for (name, step) in [
        (
            "effect",
            "owner # none /\\ owner' = owner /\\ x' = IF owner = One THEN 1 ELSE 0",
        ),
        ("guard", "owner = One /\\ owner' = owner /\\ x' = 1 - x"),
        // One process keeps `x`, the others change it.
        (
            "unchanged",
            "\\/ owner = One /\\ owner' = owner /\\ x' = x\n        \
             \\/ owner \\in P \\ {One} /\\ owner' = owner /\\ x' = 1 - x",
        ),
        // Every step has a partner with its effect, but one process takes the
        // step to `x = 1` twice and the others once.
        (
            "copies",
            "\\/ owner = One /\\ owner' = owner \
             /\\ \\E i \\in {1, 2} : x' = (IF owner = One THEN 1 ELSE 0)\n        \
             \\/ owner = One /\\ owner' = owner /\\ x' = (IF owner = One THEN 0 ELSE 1)\n        \
             \\/ owner \\in P \\ {One} /\\ owner' = owner /\\ x' = (IF owner = One THEN 0 ELSE 1)\n        \
             \\/ owner \\in P \\ {One} /\\ owner' = owner /\\ x' = (IF owner = One THEN 1 ELSE 0)",
        ),
    ] {
        asymmetric(
            name,
            "x \\in {0, 1} /\\ owner = none",
            step,
            "x < 2",
            "asymmetric action witnesses",
        )?;
    }
    Ok(())
}

/// Only the invariant of one process has no value.
#[test]
fn an_asymmetric_failure_is_refused() -> Checked {
    asymmetric(
        "failure",
        "x \\in {0, 1} /\\ owner = none",
        "UNCHANGED <<x, owner>>",
        "owner = One => 1 \\div x = 1",
        "asymmetric states where an operator fails",
    )
}

/// The owner is lost only from states that no behavior reaches: the layout
/// need not hold `lost`, and the values there must not break the symmetry.
#[test]
fn a_symmetric_model_agrees_with_core() -> Checked {
    let cfg = "CONSTANTS\n none = none\n lost = lost\n P = {a, b}\nINIT Init\nNEXT Next\n\
               INVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    for (name, next) in [
        (
            "symmetric-counter",
            r"\E p \in P : owner' = p /\ x' = IF x < 2 THEN x + 1 ELSE x",
        ),
        (
            "symmetric-unreached",
            r"\/ x = 0 /\ x' = 1 /\ \E p \in P : owner' = p
        \/ x = 1 /\ x' = 0 /\ owner' = IF owner = none THEN lost ELSE none",
        ),
    ] {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Integers, TLC\nCONSTANTS P, none, lost\n\
             VARIABLES x, owner\nInit == x = 0 /\\ owner = none\nNext == {next}\n\
             Inv == x < 3\nSym == Permutations(P)\n====\n"
        );
        let (core, status, row) = symbolic_golden::inline(name, &module, cfg)?;
        assert_eq!(core["verdict"], "success", "{name}: {core}");
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        let (_, compiled) = symbolic_golden::strategy(name, &module, cfg, Strategy::compiled(1))?;
        for key in ["distinct", "generated"] {
            let expected = core["statistics"][key].as_u64();
            assert!(expected.is_some(), "{name}: {core}");
            assert_eq!(number(&row, key), expected, "{name} {key}");
            assert_eq!(number(&compiled, key), expected, "{name}: {compiled:?}");
        }
    }
    Ok(())
}
