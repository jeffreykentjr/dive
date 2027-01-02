//! `f' \in [D -> S]` with a later conjunct `\A j \in E : f'[j] = e`.
//!
//! The `\A` gives the value of every key in `E`, so only the other keys are
//! listed. The counts are TLC's, which lists every function. `g'` takes its
//! values after the `\A` or before the choice: before, the `\A` stands after the
//! last assignment.

use crate::symbolic_golden;

use dive_api::symbolic::{Row, Status, Strategy};
use symbolic_golden::{Checked, evaluation, number, strategy};

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

const ANY: &str = "f' \\in [P -> 0..2]";
/// The keys but one, as in `\A j \in Servers \ {i} : log'[j] = log[j]`.
const OTHERS: &str = "P \\ {i}";
const SAME: &str = "f[j]";

fn module(conjuncts: &[&str]) -> String {
    let action = conjuncts.join("\n    /\\ ");
    format!(
        "---- MODULE Model ----
EXTENDS Integers
VARIABLES f, g
P == 1..3
TypeOK == f \\in [P -> 0..2] /\\ g \\in 0..3
Init == f = [k \\in P |-> 0] /\\ g \\in 1..2
Next == \\E i \\in P :
    /\\ {action}
====
"
    )
}

/// The action with `g'` last, and with `g'` first.
fn orders(choice: &str, between: &str, keys: &str, value: &str) -> [String; 2] {
    let given = format!("\\A j \\in {keys} : f'[j] = {value}");
    let other = "g' \\in {1, g}";
    [
        module(&[choice, between, &given, other]),
        module(&[other, choice, between, &given]),
    ]
}

fn searches() -> [Strategy; 2] {
    [Strategy::Symbolic, Strategy::compiled(1)]
}

fn answer(name: &str, module: &str, search: Strategy) -> Result<Row, Box<dyn std::error::Error>> {
    let (status, row) = strategy(name, module, CONFIG, search)?;
    assert_eq!(status, Status::Success, "{module}: {row:?}");
    Ok(row)
}

fn counts(name: &str, module: &str, expected: [u64; 3]) -> Checked {
    for search in searches() {
        let row = answer(name, module, search)?;
        let found = ["generated", "distinct", "depth"].map(|key| number(&row, key));
        assert_eq!(found, expected.map(Some), "{module}: {row:?}");
    }
    Ok(())
}

#[test]
fn given_keys_leave_the_counts_of_the_full_list() -> Checked {
    for (choice, between, keys, value, expected) in [
        (ANY, "TRUE", OTHERS, SAME, [731, 54, 4]),
        (ANY, "f'[i] > f[i]", OTHERS, SAME, [245, 54, 4]),
        (ANY, "f'[i] # 1", OTHERS, "1", [128, 14, 2]),
        // The keys and the values depend on the state.
        (ANY, "f'[g] # 1", "P \\ {g}", SAME, [50, 6, 3]),
        (
            "f' \\in [P -> 0..1]",
            "TRUE",
            "{k \\in P : f[k] = 0}",
            "0",
            [11, 2, 1],
        ),
        (
            ANY,
            "TRUE",
            OTHERS,
            "IF j = g THEN 0 ELSE f[j]",
            [731, 54, 4],
        ),
        // Every key, and none.
        (ANY, "TRUE", "P", "(f[j] + 1) % 3", [29, 6, 3]),
        ("f' \\in [P -> 0..1]", "f'[i] = 1", "{}", SAME, [290, 16, 2]),
        // The set depends on the state.
        (
            "f' \\in [P -> {0, f[i], g}]",
            "TRUE",
            OTHERS,
            SAME,
            [227, 35, 6],
        ),
        // Two true arms are two successors only before the last assignment.
        (ANY, "f'[i] = 0", OTHERS, SAME, [11, 2, 1]),
    ] {
        for module in orders(choice, between, keys, value) {
            counts("given-keys", &module, expected)?;
        }
    }
    Ok(())
}

/// A given value that is not in the set is the value of no function.
#[test]
fn a_value_outside_the_set_gives_no_successor() -> Checked {
    for (choice, value) in [
        (ANY, "f[j] + 3"),
        ("f' \\in [P -> {0, 2}]", "(f[j] + 1) % 3"),
        ("f' \\in [P -> {}]", SAME),
    ] {
        for module in orders(choice, "TRUE", OTHERS, value) {
            counts("given-outside", &module, [2, 2, 1])?;
        }
    }
    Ok(())
}

/// A second `\A` over the same keys is a test like any other conjunct.
#[test]
fn a_key_given_twice_keeps_one_value() -> Checked {
    for (second, expected) in [("f[j]", [731, 54, 4]), ("f[j] + 1", [2, 2, 1])] {
        let module = module(&[
            "g' \\in {1, g}",
            ANY,
            "\\A j \\in P \\ {i} : f'[j] = f[j]",
            &format!("\\A j \\in P \\ {{i}} : f'[j] = {second}"),
        ]);
        counts("given-twice", &module, expected)?;
    }
    Ok(())
}

/// TLC evaluates a conjunct in between for every function of the set, also for
/// one that the `\A` rejects.
#[test]
fn an_error_in_between_is_not_lost() -> Checked {
    for (between, keys, value, exit) in [
        // At the key that is free, and where no function is left.
        ("2 \\div f'[i] > 0", OTHERS, SAME, Some(255)),
        ("2 \\div (f[i] - f[i]) > 0", OTHERS, "f[j] + 3", Some(255)),
        // At a key that is given, where the given value has no error.
        ("2 \\div f'[1] > 0", "P", "1", None),
        // At a key outside the domain.
        ("f'[4] = 0", OTHERS, SAME, None),
    ] {
        let [last, _] = orders(ANY, between, keys, value);
        for search in searches() {
            let (status, row) = strategy("given-error", &last, CONFIG, search)?;
            match exit {
                Some(exit) => evaluation(status, &row, exit, true),
                None => assert_eq!(status, Status::Unsupported, "{last}: {row:?}"),
            }
        }
    }
    Ok(())
}

/// An error in a given value, or at a key that the domain does not have, is
/// one of the `\A`, which a false conjunct in between keeps from being read.
#[test]
fn an_error_in_the_quantifier_is_not_lost() -> Checked {
    for (keys, value) in [(OTHERS, "2 \\div f[j]"), ("(P \\cup {4}) \\ {i}", "0")] {
        for module in orders(ANY, "TRUE", keys, value) {
            for search in searches() {
                let (status, row) = strategy("given-partial", &module, CONFIG, search)?;
                assert_ne!(status, Status::Success, "{module}: {row:?}");
            }
        }
        for module in orders(ANY, "f[1] > 0", keys, value) {
            counts("given-guarded", &module, [2, 2, 1])?;
        }
    }
    Ok(())
}

/// The set has 3^12 functions, more than are listed.
#[test]
fn a_set_too_large_to_list_is_read_where_its_keys_are_given() -> Checked {
    let text = module(&[ANY, "\\A j \\in P \\ {i} : f'[j] = f[j]", "g' = g"])
        .replace("1..3", "1..12")
        .replace("g \\in 1..2", "g = 1")
        .replace(
            "TypeOK ==",
            "TypeOK == (\\A a, b \\in P : f[a] = 0 \\/ f[b] = 0 \\/ a = b) /\\",
        );
    for search in searches() {
        let (status, row) = strategy("given-large", &text, CONFIG, search)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(number(&row, "depth"), Some(3), "{row:?}");
    }
    Ok(())
}
