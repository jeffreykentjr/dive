//! A declared layout with a field of more than 256 alternatives.
//!
//! The search first tries the layout of the values the reached states take. The
//! type invariant is checked there as any other. Where that attempt does not
//! answer within its budget, the declared layout is used.

use crate::symbolic_golden;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Mode, Outcome, ProofKey, Row, Status, Strategy,
};
use symbolic_golden::{Checked, inline, number, strategy};

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// `log` takes 6 of its 1,365 values, in six steps.
fn log(numbers: &str, last: &str) -> String {
    format!(
        "---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLES log, n
Logs == UNION {{[1..k -> 0..3] : k \\in 0..5}}
TypeOK == log \\in Logs /\\ n \\in {numbers}
Init == log = <<>> /\\ n = 0
Next == /\\ n < 5
        /\\ n' = n + 1
        /\\ log' = Append(log, IF n < 4 THEN n ELSE {last})
Short == Len(log) < 5
====
"
    )
}

fn searches() -> [Strategy; 3] {
    [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::compiled(4),
    ]
}

fn layout(row: &Row) -> Option<&str> {
    row.get("layout").and_then(Json::as_str)
}

fn counts(row: &Row) -> [Option<u64>; 3] {
    ["distinct", "generated", "depth"].map(|key| number(row, key))
}

#[test]
fn the_reached_values_make_the_layout() -> Checked {
    for search in searches() {
        let (status, row) = strategy("wide-reached", &log("0..5", "0"), CONFIG, search)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(layout(&row), Some("inferred"), "{row:?}");
        assert_eq!(counts(&row), [Some(6), Some(6), Some(6)], "{row:?}");
    }
    Ok(())
}

/// The last step alone breaks the type invariant, in `n` or in `log`. Without
/// that conjunct there is no violation, and another invariant that fails there
/// is reported by its own name.
#[test]
fn a_late_violation_of_the_type_invariant_is_found() -> Checked {
    let short = format!("{CONFIG}INVARIANT Short\n");
    for (name, module, config, violated) in [
        ("wide-number", log("0..4", "0"), CONFIG, "TypeOK"),
        ("wide-log", log("0..5", "4"), CONFIG, "TypeOK"),
        ("wide-short", log("0..5", "0"), &*short, "Short"),
    ] {
        let (core, _, _) = inline(name, &module, config)?;
        assert_eq!(core["verdict"], "invariant-violation", "{name}: {core}");
        for search in searches() {
            let (status, row) = strategy(name, &module, config, search)?;
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(layout(&row), Some("inferred"), "{name}: {row:?}");
            assert_eq!(
                row.get("ending")
                    .and_then(|ending| ending.get("name"))
                    .and_then(Json::as_str),
                Some(violated),
                "{name}: {row:?}"
            );
            assert_eq!(number(&row, "depth"), Some(6), "{name}: {row:?}");
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        }
    }
    Ok(())
}

/// `x` takes more values than an inferred field grows to.
#[test]
fn a_field_that_takes_most_of_its_values_keeps_the_declared_layout() -> Checked {
    let module = |last: u32| {
        format!(
            "---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \\in 0..{last}
Init == x = 0
Next == x' = (x + 1) % 301
====
"
        )
    };
    for search in searches() {
        let (status, row) = strategy("wide-counter", &module(300), CONFIG, search.clone())?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_ne!(layout(&row), Some("inferred"), "{row:?}");
        assert_eq!(counts(&row), [Some(301), Some(302), Some(301)], "{row:?}");
        // One value is missing, and a reached state takes it.
        let (status, row) = strategy("wide-counter-late", &module(299), CONFIG, search)?;
        assert_ne!(status, Status::Success, "{row:?}");
    }
    Ok(())
}

/// Induction quantifies over every state of the declared layout.
#[test]
fn induction_keeps_the_declared_layout() -> Checked {
    let folder = std::env::temp_dir().join(format!("dive-wide-induction-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let (module, config) = (folder.join("Model.tla"), folder.join("Model.cfg"));
    std::fs::write(&module, log("0..5", "0"))?;
    std::fs::write(&config, CONFIG)?;
    let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request.mode = Mode::ProveInductive;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    std::fs::remove_dir_all(&folder)?;
    assert!(matches!(outcome, Outcome::Done(_)), "{outcome:?}");
    let row = rows.pop().ok_or("no row")?;
    assert_ne!(layout(&row), Some("inferred"), "{row:?}");
    Ok(())
}

/// `pairs` pairs of bits and a last step that sets `w`. The pairs flip together,
/// or stay 0 while `digits` octal digits count to the end.
fn paired(wide: u32, pairs: usize, digits: usize, last: u32) -> String {
    let bits: Vec<String> = ["x", "y"]
        .iter()
        .flat_map(|side| (0..pairs).map(move |at| format!("{side}{at}")))
        .collect();
    let digit: Vec<String> = (0..digits).map(|at| format!("d{at}")).collect();
    let all = [
        vec!["w".to_owned(), "n".to_owned()],
        bits.clone(),
        digit.clone(),
    ]
    .concat();
    let kept = |moved: &[String]| {
        let kept: Vec<&str> = all
            .iter()
            .filter(|name| !moved.contains(name))
            .map(String::as_str)
            .collect();
        format!("UNCHANGED <<{}>>", kept.join(", "))
    };
    let mut steps = Vec::new();
    for at in (0..pairs).filter(|_| digits == 0) {
        let (x, y) = (format!("x{at}"), format!("y{at}"));
        steps.push(format!(
            "(n = 0 /\\ {x}' = 1 - {x} /\\ {y}' = 1 - {y} /\\ {})",
            kept(&[x.clone(), y.clone()])
        ));
    }
    for at in 0..digits {
        let carried: Vec<String> = digit[..=at].to_vec();
        let low = digit[..at]
            .iter()
            .map(|name| format!("{name} = 7 /\\ {name}' = 0 /\\ "))
            .collect::<Vec<_>>()
            .concat();
        let name = &digit[at];
        steps.push(format!(
            "(n = 0 /\\ {low}{name} < 7 /\\ {name}' = {name} + 1 /\\ {})",
            kept(&carried)
        ));
    }
    let full = (0..pairs)
        .filter(|_| digits == 0)
        .map(|at| format!("x{at} = 1 /\\ "))
        .chain(digit.iter().map(|name| format!("{name} = 7 /\\ ")))
        .collect::<Vec<_>>()
        .concat();
    steps.push(format!(
        "({full}n = 0 /\\ n' = 1 /\\ w' = {last} /\\ {})",
        kept(&["w".to_owned(), "n".to_owned()])
    ));
    let ranges = bits
        .iter()
        .map(|name| format!(" /\\ {name} \\in 0..1"))
        .chain(digit.iter().map(|name| format!(" /\\ {name} \\in 0..7")))
        .collect::<Vec<_>>()
        .concat();
    let zero = all
        .iter()
        .map(|name| format!(" /\\ {name} = 0"))
        .collect::<Vec<_>>()
        .concat();
    format!(
        "---- MODULE Model ----
EXTENDS Integers
VARIABLES {}
TypeOK == w \\in 0..{wide} /\\ n \\in 0..1{ranges}
Init == TRUE{zero}
Next == {}
====
",
        all.join(", "),
        steps.join(" \\/ ")
    )
}

/// The check within `megabytes` of memory.
fn within(
    name: &str,
    module: &str,
    search: Strategy,
    megabytes: u64,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let (file, config) = (folder.join("Model.tla"), folder.join("Model.cfg"));
    std::fs::write(&file, module)?;
    std::fs::write(&config, CONFIG)?;
    let mut request = CheckRequest::new(file, config, search);
    request.proof_key = ProofKey::None;
    request.budget.max_memory = Some(megabytes << 20);
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    std::fs::remove_dir_all(&folder)?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("{outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// The layout of the reached values has 30 bits, so its bitset takes 128 MiB.
/// Where that does not fit, the states are kept in rows.
#[test]
fn a_small_memory_limit_ends_no_check_that_the_declared_layout_answers() -> Checked {
    for (last, expected) in [(5, Status::Success), (1000, Status::Violation)] {
        let module = paired(999, 14, 0, last);
        for search in searches() {
            for megabytes in [48, 250] {
                let (status, row) = within("wide-small", &module, search.clone(), megabytes)?;
                assert_eq!(status, expected, "{megabytes}: {row:?}");
                if status == Status::Success {
                    assert_eq!(number(&row, "distinct"), Some(16_385), "{row:?}");
                } else {
                    assert_eq!(number(&row, "depth"), Some(16), "{row:?}");
                    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                }
            }
        }
    }
    Ok(())
}

/// The attempt is not made where its managers could take what the check needs.
#[test]
fn the_least_memory_has_no_attempt() -> Checked {
    let module = paired(999, 14, 0, 5);
    let (status, row) = within("wide-least", &module, Strategy::compiled(1), 24)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(number(&row, "distinct"), Some(16_385), "{row:?}");
    assert_ne!(layout(&row), Some("inferred"), "{row:?}");
    Ok(())
}

/// A narrow layout has no attempt; its bitset gives way to rows too.
#[test]
fn a_bitset_that_does_not_fit_gives_way_to_rows() -> Checked {
    let module = paired(5, 14, 0, 5);
    for (megabytes, dense) in [(48, false), (1100, true)] {
        let (status, row) = within("narrow-rows", &module, Strategy::compiled(1), megabytes)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(number(&row, "distinct"), Some(16_385), "{row:?}");
        assert_eq!(number(&row, "state_bits"), Some(32), "{row:?}");
        assert_eq!(number(&row, "membership_bits") != Some(0), dense, "{row:?}");
    }
    Ok(())
}

/// The counterexample has 513 states. It fits the memory of the check and not
/// the half that the attempt has. A trace that fits is validated and reported.
/// Where it fits neither, the check stops: there is no violation and no trace,
/// and the property is only named as unconfirmed.
#[test]
fn a_violation_of_the_attempt_is_not_lost() -> Checked {
    let module = paired(999, 15, 3, 1000);
    for (megabytes, expected) in [(56, Status::Violation), (32, Status::Stopped)] {
        let (status, row) = within("wide-long", &module, Strategy::compiled(1), megabytes)?;
        assert_eq!(status, expected, "{megabytes}: {row:?}");
        let text = |name: &str| row.get(name).and_then(Json::as_str);
        let mut exit = ExitStatus::default();
        exit.observe(&row);
        let code = exit.code(status, ExitConvention::Tlc);
        if status == Status::Violation {
            assert_eq!(code, 12, "{row:?}");
            assert_eq!(text("verdict"), Some("invariant-violation"), "{row:?}");
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            assert!(row.get("unconfirmed_violation").is_none(), "{row:?}");
        } else {
            assert_eq!(code, 5, "{row:?}");
            assert_eq!(text("verdict"), Some("stopped"), "{row:?}");
            assert!(text("reason").is_some(), "{row:?}");
            assert_eq!(text("unconfirmed_violation"), Some("invariant TypeOK"));
            for absent in ["trace", "trace_validated"] {
                assert!(row.get(absent).is_none(), "{absent}: {row:?}");
            }
        }
    }
    Ok(())
}

/// Each new value of `w` comes after a full search of the bits. The searches of
/// the layouts that are left count as work, so the attempt ends after a few.
#[test]
fn costly_searches_end_the_attempt() -> Checked {
    let counters = 9;
    let names: Vec<String> = (0..counters).map(|at| format!("b{at}")).collect();
    let kept = |moved: &str| {
        let kept: Vec<&str> = ["w", "s"]
            .into_iter()
            .chain(names.iter().map(String::as_str))
            .filter(|name| !moved.split(' ').any(|other| other == *name))
            .collect();
        format!("UNCHANGED <<{}>>", kept.join(", "))
    };
    let each = |text: &str| -> String {
        names
            .iter()
            .map(|name| format!(" /\\ {name} {text}"))
            .collect::<Vec<_>>()
            .concat()
    };
    let steps = names
        .iter()
        .map(|name| format!("({name}' = ({name} + 1) % 2 /\\ {}) \\/ ", kept(name)))
        .collect::<Vec<_>>()
        .concat();
    let module = format!(
        "---- MODULE Model ----
EXTENDS Integers
VARIABLES w, s, {}
TypeOK == w \\in 0..999 /\\ s \\in 0..30{}
Init == w = 0 /\\ s = 0{}
Next == {steps}(s < 30{} /\\ s' = s + 1 /\\ w' = (w + 37) % 1000 /\\ {})
====
",
        names.join(", "),
        each("\\in 0..1"),
        each("= 0"),
        each("= 1"),
        kept("w s"),
    );
    let (status, row) = strategy("wide-costly", &module, CONFIG, Strategy::compiled(1))?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(number(&row, "distinct"), Some(31 << counters), "{row:?}");
    assert_ne!(layout(&row), Some("inferred"), "{row:?}");
    Ok(())
}
