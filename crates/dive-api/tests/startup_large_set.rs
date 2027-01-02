//! A constant set too large to enumerate, named where nothing enumerates
//! it, is not converted into the core's store (issue #2272).
#![allow(clippy::expect_used, reason = "checked-in fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::Value;

#[test]
fn large_constant_sets_match_tlc_in_both_profiles() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let spec = repo.join("conformance/corpus/startup-large-set/specifications/LargeSet");
    let golden = repo
        .join("conformance/golden/tlc-2026.10.06.014338/startup-large-set/specifications/LargeSet");
    for name in ["Unreached", "Member", "Union"] {
        let expected: Value = serde_json::from_str(
            &std::fs::read_to_string(golden.join(format!("{name}.cfg.json"))).expect("golden"),
        )
        .expect("JSON");
        let counts = &expected["result"]["counts"];
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: spec.join("LargeSet.tla"),
                config: Some(spec.join(format!("{name}.cfg"))),
                workers: Some(1),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                ..Default::default()
            })
            .expect("check");
            let doc = report.to_json();
            assert_eq!(doc["engine"], "core", "{doc:#}");
            for (count, want) in [
                ("generated", &counts["states_generated"]),
                ("distinct", &counts["distinct_states"]),
            ] {
                assert!(want.is_u64(), "{name}: {expected:#}");
                assert_eq!(&doc["statistics"][count], want, "{name}/{compat_tlc}");
            }
        }
    }
}

/// Questions about a set of 344,373,768 elements (#2272, D-082): those TLC
/// answers from the set's expression, and one it stops on after a million
/// elements, which dive answers from as many. Nothing is built for any.
#[test]
fn questions_about_a_large_set_need_no_built_set() {
    let spec = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/large-set-questions/specifications");
    for (module, name) in [
        ("LargeSetUse", "Reads"),
        ("LargeSetAssume", "LargeSetAssume"),
    ] {
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: spec.join(format!("{module}/{module}.tla")),
                config: Some(spec.join(format!("{module}/{name}.cfg"))),
                workers: Some(1),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                ..Default::default()
            })
            .expect("check");
            let doc = report.to_json();
            assert_eq!(doc["engine"], "core", "{doc:#}");
            assert_eq!(doc["verdict"], "success", "{name}/{compat_tlc}: {doc:#}");
            assert_eq!(doc["statistics"]["generated"], 3, "{name}/{compat_tlc}");
            assert_eq!(doc["statistics"]["distinct"], 3, "{name}/{compat_tlc}");
        }
    }
}

/// `Big # {}` is answered wherever the model asks (#2272).
#[test]
fn a_large_set_is_not_empty_in_every_position() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-large-nonempty-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Large.tla");
    std::fs::write(
        &file,
        r"---- MODULE Large ----
EXTENDS Naturals
VARIABLE x
Big == {f \in [1..9 -> 1..9] : f[1] < 9}
Init == x = 0
Step == x < 2 /\ x' = x + 1
Guarded == Big # {} /\ Step
Start == Init /\ Big # {}
Nonempty == Big # {}
Moves == [][Big # {}]_x
====
",
    )?;
    for config in [
        "INIT Init\nNEXT Guarded\n",
        "INIT Start\nNEXT Step\n",
        "INIT Init\nNEXT Step\nINVARIANT Nonempty\n",
        "INIT Init\nNEXT Step\nCONSTRAINT Nonempty\n",
        "INIT Init\nNEXT Step\nPROPERTY Moves\n",
    ] {
        let path = dir.join("Large.cfg");
        std::fs::write(&path, format!("{config}CHECK_DEADLOCK FALSE\n"))?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(path.clone()),
                workers: Some(1),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                ..Default::default()
            })?;
            let doc = report.to_json();
            assert_eq!(doc["verdict"], "success", "{config}/{compat_tlc}: {doc:#}");
            assert_eq!(doc["statistics"]["distinct"], 3, "{config}/{compat_tlc}");
        }
    }
    Ok(())
}

/// `Big` keeps its first element and its predicate fails on the second. No
/// question that TLC answers by building the set is answered from the first,
/// wherever the model asks: the pinned TLC ends each with an evaluation error,
/// which some positions refuse by name.
#[test]
fn an_error_after_the_first_element_is_found_in_every_position()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-large-failing-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Failing.tla");
    let config = dir.join("Failing.cfg");
    let questions = [
        "Big # {}",
        "~(Big = {})",
        "Big # {<<1, 1>>}",
        "Cardinality(Big) > 0",
        "(CHOOSE f \\in Big : TRUE) = <<1, 1>>",
        "\\E f \\in Big : TRUE",
        "~(\\A f \\in Big : FALSE)",
        "UNION {Big} # {}",
        "DOMAIN [f \\in Big |-> 1] # {}",
        "(Big \\cup {<<0, 0>>}) # {}",
    ];
    let positions = [
        ("INIT Init\nNEXT Guarded\n", 75),
        ("INIT Start\nNEXT Step\n", 75),
        ("INIT Init\nNEXT Step\nINVARIANT Holds\n", 75),
        ("INIT Init\nNEXT Step\nCONSTRAINT Holds\n", 75),
        ("INIT Init\nNEXT Step\nPROPERTY Moves\n", 75),
        ("INIT Init\nNEXT Step\n", 10),
    ];
    for (n, question) in questions.into_iter().enumerate() {
        for (at, (cfg, exit)) in positions.into_iter().enumerate() {
            // Every question in the invariant, and every position for two.
            if n > 1 && at != 2 && at != 5 {
                continue;
            }
            let assume = if exit == 10 {
                format!("ASSUME {question}\n")
            } else {
                String::new()
            };
            std::fs::write(
                &file,
                format!(
                    r"---- MODULE Failing ----
EXTENDS Integers, FiniteSets
VARIABLE x
Big == {{f \in [1..2 -> 1..4097] : IF f = <<1, 2>> THEN 1 \div 0 = 1 ELSE TRUE}}
{assume}Holds == x < 9 /\ {question}
Init == x = 0
Step == x < 2 /\ x' = x + 1
Guarded == {question} /\ Step
Start == Init /\ {question}
Moves == [][{question}]_x
===="
                ),
            )?;
            std::fs::write(&config, format!("{cfg}CHECK_DEADLOCK FALSE\n"))?;
            for compat_tlc in [false, true] {
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(config.clone()),
                    workers: Some(1),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    ..Default::default()
                })?;
                let doc = report.to_json();
                let status = report.exit_code_for(ExitConvention::Tlc);
                let what = format!("{question} at {cfg:?}, tlc {compat_tlc}: {doc:#}");
                let errors: &[u8] = if exit == 10 { &[10] } else { &[3, 75, 76, 255] };
                assert!(errors.contains(&status), "{status}: {what}");
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// The search and the validator decide a set of more elements than TLC
/// builds the same way, so the violation is confirmed.
#[test]
fn a_violation_about_a_large_set_is_confirmed() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-large-violated-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Violated.tla");
    let config = dir.join("Violated.cfg");
    std::fs::write(
        &file,
        r"---- MODULE Violated ----
EXTENDS Integers
VARIABLE x
Big == {f \in [1..9 -> 1..9] : f # <<9, 9, 9, 9, 9, 9, 9, 9, 9>>}
Init == x = 0
Step == x < 2 /\ x' = x + 1
Equal == x < 1 \/ Big = {<<1, 1, 1, 1, 1, 1, 1, 1, 1>>}
Empty == x < 1 \/ Big = {}
====",
    )?;
    for name in ["Equal", "Empty"] {
        std::fs::write(&config, format!("INIT Init\nNEXT Step\nINVARIANT {name}\n"))?;
        let report = check_file(&CheckRequest {
            file: file.clone(),
            config: Some(config.clone()),
            workers: Some(1),
            seed: Some(0),
            fp: Some(0),
            ..Default::default()
        })?;
        let doc = report.to_json();
        assert_eq!(report.exit_code_for(ExitConvention::Tlc), 12, "{doc:#}");
        assert_eq!(doc["statistics"]["distinct"], 2, "{doc:#}");
        assert_eq!(doc["counterexample"]["validation"], "valid", "{doc:#}");
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// A state that holds a set too large to list is refused by name.
#[test]
fn a_large_set_that_must_be_built_is_refused() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-built-set-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Built.tla");
    std::fs::write(
        &file,
        "---- MODULE Built ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = {}\n\
         Next == x' = [1..9 -> 1..9] \\cup {x}\n====\n",
    )?;
    std::fs::write(dir.join("Built.cfg"), "INIT Init\nNEXT Next\n")?;
    for compat_tlc in [false, true] {
        let report = check_file(&CheckRequest {
            file: file.clone(),
            config: Some(dir.join("Built.cfg")),
            workers: Some(1),
            compat_tlc,
            seed: Some(0),
            fp: Some(0),
            ..Default::default()
        })?;
        let doc = report.to_json();
        assert_eq!(doc["verdict"], "unsupported", "{doc:#}");
        assert!(
            doc["message"]
                .as_str()
                .is_some_and(|m| m.contains("a set of more than 2^24 elements")),
            "{doc:#}"
        );
    }
    Ok(())
}

/// An infinite domain makes accidental enumeration visible without allocating
/// a huge finite set. The filter predicate still has to run on each member.
#[test]
fn selected_filters_stay_lazy() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-projected-set-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Projected.tla");
    let config = dir.join("Projected.cfg");
    std::fs::write(
        &file,
        r"---- MODULE Projected ----
EXTENDS Naturals
VARIABLE x
Big == {i \in Nat : i < 2}
T == <<[r |-> Big], 0>>
R == [a |-> <<1, <<Big>>>>]
F == [a \in 1..2 |-> [k |-> Big]]
Init == x = 0
Step == x < 3 /\ x' = x + 1
Tuple == x \in T[1].r /\ Step
Record == x \in R.a[2][1] /\ Step
Function == x \in F[2].k /\ Step
Negative == x \notin T[1].r /\ Step
BadDomain == x \in F[3].k /\ Step
Sibling == x \in <<1 \div x, Big>>[2] /\ Step
====",
    )?;
    // Pinned TLC at one worker. Never skip an out-of-domain application
    // or an error in another tuple component to get to the filter.
    let cases = [
        ("Tuple", 3, 0),
        ("Record", 3, 0),
        ("Function", 3, 0),
        ("Negative", 1, 0),
        ("BadDomain", 1, 75),
        ("Sibling", 1, 255),
    ];
    for (next, depth, exit) in cases {
        std::fs::write(
            &config,
            format!("INIT Init\nNEXT {next}\nCHECK_DEADLOCK FALSE\n"),
        )?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(config.clone()),
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                compat_tlc,
                ..Default::default()
            })?;
            let doc = report.to_json();
            let status = report.exit_code_for(ExitConvention::Tlc);
            assert_eq!(status, exit, "{next}: {doc}");
            for field in ["distinct", "generated", "depth"] {
                assert_eq!(doc["statistics"][field], depth, "{next}: {doc}");
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// A filter of 16,777,217 numbers whose predicate fails on the first is an
/// error of the first state that asks about it, as in TLC (exit 75, one
/// state), whichever number the state holds.
#[test]
fn an_error_in_a_large_filter_of_numbers_is_reported() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-number-filter-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Numbers.tla");
    std::fs::write(
        &file,
        r"---- MODULE Numbers ----
EXTENDS Naturals
VARIABLE x
Big == {i \in 1..16777217 : i.a = 1}
Init == x = 0
Step == x < 3 /\ x' = x + 1
Apart == x \notin Big
Guarded == Apart /\ Step
====
",
    )?;
    for config in [
        "INIT Init\nNEXT Step\nINVARIANT Apart\n",
        "INIT Init\nNEXT Guarded\n",
    ] {
        let path = dir.join("Numbers.cfg");
        std::fs::write(&path, format!("{config}CHECK_DEADLOCK FALSE\n"))?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(path.clone()),
                workers: Some(1),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                ..Default::default()
            })?;
            let doc = report.to_json();
            let status = report.exit_code_for(ExitConvention::Tlc);
            assert_eq!(status, 75, "{config}/{compat_tlc}: {doc:#}");
            for field in ["generated", "distinct", "depth"] {
                assert_eq!(
                    doc["statistics"][field], 1,
                    "{config}/{compat_tlc}: {doc:#}"
                );
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

const LEFT: &str = r"---- MODULE Left ----
EXTENDS Naturals, FiniteSets
CONSTANT C
VARIABLE x
None == {f \in [1..9 -> 1..9] : f[1] = 10}
Few == {i \in 1..16777217 : i > 16777214}
Wrong == {i \in 1..16777217 : i > 9 /\ i.a = 1}
Swap == {i \in 1..16777217 : i < 9}
AtOnce == {i \in 1..16777217 : i.a = 1}
Small == {i \in 1..200000 : i > 199999}
Init == x = 0
Step == x < 2 /\ x' = x + 1
Unneeded == (x > 9 => None # {}) /\ Step
UnneededWrong == (x > 9 => Wrong # {}) /\ Step
NeededWrong == (x = 1 => Cardinality(Wrong) = 0) /\ Step
SettledError == (x > 9 => AtOnce # {}) /\ Step
Smaller == (x > 9 => Small # {}) /\ Step
Counted == x < 60 /\ Cardinality(Few) = 3 /\ x' = x + 1
Bound == x < 60 /\ x' = IF {i \in Few : i < x} = {} THEN x + 1 ELSE 0
Joined == x' \in Few \cup {0}
Replaced == (x > 9 => C = {}) /\ Step
====
";

/// `NeededWrong` of [`LEFT`] and nothing else. The TLC profile evaluates every
/// constant definition at start-up, in the check and each time the error is
/// confirmed.
const WRONG: &str = r"---- MODULE Left ----
EXTENDS Naturals, FiniteSets
CONSTANT C
VARIABLE x
Wrong == {i \in 1..16777217 : i > 9 /\ i.a = 1}
Init == x = 0
Step == x < 2 /\ x' = x + 1
NeededWrong == (x = 1 => Cardinality(Wrong) = 0) /\ Step
====
";

/// What a run says of the model and of its start-up definitions.
fn left(
    dir: &std::path::Path,
    next: &str,
    more: &str,
    change: impl FnOnce(&mut CheckRequest),
) -> Result<Value, Box<dyn std::error::Error>> {
    left_in(LEFT, dir, next, more, change)
}

/// [`left`] of another text of the module.
fn left_in(
    module: &str,
    dir: &std::path::Path,
    next: &str,
    more: &str,
    change: impl FnOnce(&mut CheckRequest),
) -> Result<Value, Box<dyn std::error::Error>> {
    std::fs::create_dir_all(dir)?;
    std::fs::write(dir.join("Left.tla"), module)?;
    let config = dir.join(format!("{next}.cfg"));
    let constant = if more.contains("CONSTANT") {
        ""
    } else {
        "CONSTANT C = 0\n"
    };
    std::fs::write(
        &config,
        format!("INIT Init\nNEXT {next}\nCHECK_DEADLOCK FALSE\n{constant}{more}"),
    )?;
    let mut request = CheckRequest {
        file: dir.join("Left.tla"),
        config: Some(config),
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..Default::default()
    };
    change(&mut request);
    let report = check_file(&request)?;
    let mut doc = report.to_json();
    doc["exit"] = report.exit_code_for(ExitConvention::Tlc).into();
    Ok(doc)
}

/// A filter over more than 2^24 elements is not evaluated at start-up when
/// no state needs it, and its error is then not one of the run (#2575).
#[test]
fn a_large_filter_no_state_needs_is_not_evaluated() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-left-unneeded-{}", std::process::id()));
    for (next, more) in [
        ("Unneeded", ""),
        ("UnneededWrong", ""),
        ("Replaced", "CONSTANT C <- Swap\n"),
    ] {
        for compat_tlc in [false, true] {
            let doc = left(&dir, next, more, |r| r.compat_tlc = compat_tlc)?;
            assert_eq!(doc["verdict"], "success", "{next}/{compat_tlc}: {doc:#}");
            assert_eq!(doc["statistics"]["distinct"], 3, "{next}/{compat_tlc}");
            let plan = &doc["core"]["metrics"]["plan"];
            assert_eq!(plan["startup_left_built"], 0, "{next}: {plan:#}");
            if !compat_tlc && next == "Unneeded" {
                assert_eq!(plan["startup_left"], 1, "{next}: {plan:#}");
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// A filter over a smaller domain, and one whose first element fails, are
/// evaluated at start-up as before.
#[test]
fn only_a_large_filter_that_takes_long_is_left_to_its_uses()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-left-others-{}", std::process::id()));
    for (next, values) in [("SettledError", 0), ("Smaller", 1)] {
        let doc = left(&dir, next, "", |_| {})?;
        assert_eq!(doc["verdict"], "success", "{next}: {doc:#}");
        let plan = &doc["core"]["metrics"]["plan"];
        assert_eq!(plan["startup_left"], 0, "{next}: {plan:#}");
        assert_eq!(plan["startup_values"], values, "{next}: {plan:#}");
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// The state that needs a filter with a failing predicate reports its error.
#[test]
fn a_large_filter_that_fails_is_an_error_where_it_is_needed()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-left-wrong-{}", std::process::id()));
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let doc = left_in(WRONG, &dir, "NeededWrong", "", |r| {
                r.compat_tlc = compat_tlc;
                r.workers = Some(workers);
            })?;
            assert_eq!(doc["exit"], 75, "{compat_tlc}/{workers}: {doc:#}");
            assert_eq!(doc["statistics"]["distinct"], 2, "{doc:#}");
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// Every use of the whole set reads one built value, also after the store
/// that holds it was compacted, and by several workers.
#[test]
fn a_large_filter_is_built_once_for_its_uses() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-left-built-{}", std::process::id()));
    for (next, distinct) in [("Counted", 61), ("Bound", 61), ("Joined", 4)] {
        for (workers, compact) in [(1, None), (4, None), (1, Some(0))] {
            let doc = left(&dir, next, "", |r| {
                r.workers = Some(workers);
                r.store_compact_bytes = compact;
            })?;
            let case = format!("{next}/{workers}/{compact:?}");
            assert_eq!(doc["verdict"], "success", "{case}: {doc:#}");
            assert_eq!(doc["statistics"]["distinct"], distinct, "{case}");
            let plan = &doc["core"]["metrics"]["plan"];
            assert_eq!(plan["startup_left"], 1, "{case}: {plan:#}");
            assert_eq!(plan["startup_left_built"], 1, "{case}: {plan:#}");
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// `S \subseteq T` over 117,649 functions visits `S` up to the first element
/// outside `T`, so an error on a later one is not reached. The independent
/// validator finds the same element, and confirms the violation (TLC: exit
/// 12, and 76 for the failing invariants, each after two states). An operand
/// of a union that fails is an error although an element of the other one
/// decides.
#[test]
fn a_large_set_is_compared_up_to_its_first_element_outside()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-subset-visit-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Visit.tla");
    std::fs::write(
        &file,
        r"---- MODULE Visit ----
EXTENDS Naturals
VARIABLE x
F == [1..6 -> 1..7]
Late(k) == {f \in F : f[1] < k \/ f[9] = 1}
Init == x = 0
Next == x < 3 /\ x' = x + 1
Outside == x = 1 => Late(7) \subseteq {f \in F : f[1] > 5}
Joined == x = 1 => (Late(7) \cup {<<x>>}) \subseteq {f \in F : f[1] > 5}
Fails == x = 1 => F \subseteq Late(7)
Part == x = 1 => (F \cup {1 \div (x - 1)}) \subseteq {f \in F : f[1] > 5}
Within == x = 1 => F \subseteq (F \cup {1 \div (x - 1)})
====
",
    )?;
    for (invariant, exit) in [
        ("Outside", 12),
        ("Fails", 76),
        // A union may hold an operand that fails, so these may be refused.
        ("Joined", 12),
        ("Part", 76),
        ("Within", 76),
    ] {
        let path = dir.join("Visit.cfg");
        std::fs::write(
            &path,
            format!("INIT Init\nNEXT Next\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"),
        )?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(path.clone()),
                workers: Some(1),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                ..Default::default()
            })?;
            let doc = report.to_json();
            let status = report.exit_code_for(ExitConvention::Tlc);
            if status == 3 && ["Joined", "Part", "Within"].contains(&invariant) {
                continue;
            }
            assert_eq!(status, exit, "{invariant}/{compat_tlc}: {doc:#}");
            assert_eq!(doc["statistics"]["distinct"], 2, "{invariant}/{compat_tlc}");
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// A filter in a `UNION` whose predicate fails is an error for TLC (exit 75)
/// although the first element of the other set decides, also in an invariant
/// that is evaluated at start-up.
#[test]
fn a_failing_filter_in_a_large_union_is_not_passed_over() -> Result<(), Box<dyn std::error::Error>>
{
    let dir = std::env::temp_dir().join(format!("dive-union-filter-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Joined.tla");
    std::fs::write(
        &file,
        r"---- MODULE Joined ----
EXTENDS Naturals
VARIABLE x
F == SUBSET (1..17)
Init == x = 0
Next == x < 3 /\ x' = x + 1
Within == UNION {F, {f \in F : 7}} \subseteq {}
Outside == ~(UNION {F, {f \in F : 7}} \subseteq {})
====
",
    )?;
    for invariant in ["Within", "Outside"] {
        let path = dir.join("Joined.cfg");
        std::fs::write(
            &path,
            format!("INIT Init\nNEXT Next\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"),
        )?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(path.clone()),
                workers: Some(1),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                ..Default::default()
            })?;
            let doc = report.to_json();
            let status = report.exit_code_for(ExitConvention::Tlc);
            assert!(
                matches!(status, 3 | 75),
                "{invariant}/{compat_tlc}: {status} {doc:#}"
            );
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// Claims about filters of two sets of one size, and what the run says. No
/// element up to the search limit decides `No`; `Bad` fails on the first.
const TWO: &[(&str, &str)] = &[
    // The value of `u` is not needed, whichever set is searched first.
    (
        "LET u == No(F) IN IF Bad(G) THEN TRUE ELSE u",
        "evaluation-error",
    ),
    (
        "LET u == No(F) IN IF Bad(F) THEN TRUE ELSE u",
        "evaluation-error",
    ),
    // Core evaluates the argument at the call, TLC after `Bad(F)`.
    ("Rec(No(F), 1)", "evaluation-error"),
    ("Bad(G) \\/ No(F)", "evaluation-error"),
    ("No(F) \\/ Bad(G)", "unsupported"),
    ("LET u == No(F) IN IF No(G) THEN TRUE ELSE u", "unsupported"),
];

/// A search that Core made in vain is left out only where it was made, not in
/// another set of the same size or for another predicate.
#[test]
fn a_search_in_vain_does_not_answer_for_another_one() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-two-large-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    for (i, (claim, expected)) in TWO.iter().enumerate() {
        for place in ["ASSUME Claim", "ASSUME D \\/ ~D\nASSUME D"] {
            let file = dir.join("Two.tla");
            std::fs::write(
                &file,
                format!(
                    r"---- MODULE Two ----
EXTENDS Integers
VARIABLE x
F == [1..5 -> 1..121]
G == [1..5 -> 2..122]
No(S) == {{f \in S : f[1] > 200}} = {{}}
Bad(S) == {{f \in S : f[1].a = 1}} = {{}}
RECURSIVE Rec(_, _)
Rec(u, n) == IF n = 0 THEN Bad(F) \/ u ELSE Rec(u, n - 1)
Claim == {claim}
D == Claim
{place}
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
"
                ),
            )?;
            let config = dir.join("Two.cfg");
            std::fs::write(&config, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")?;
            for compat_tlc in [false, true] {
                let doc = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(config.clone()),
                    workers: Some(1),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    search_limit: Some(1 << 12),
                    ..CheckRequest::default()
                })?
                .to_json();
                assert_eq!(
                    doc["verdict"], *expected,
                    "{i} {place} {compat_tlc}: {claim}: {doc:#}"
                );
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}
