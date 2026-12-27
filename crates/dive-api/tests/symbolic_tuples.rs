//! Tuples and Cartesian products in the symbolic core evaluator (#1634).
//!
//! A tuple of scalars is a scalar, `S \X T` is the finite set of them and
//! `t[i]` selects a component. The symbolic routes' counts agree with
//! Core's, and a violation is replayed at Core's depth. The Python engine
//! (`scripts/symbolic/engine.py`) reads tuples the same way.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn module(init: &str) -> String {
    format!(
        "---- MODULE Pairs ----
EXTENDS Naturals
VARIABLES p, n
TypeOK == p \\in (0..2) \\X (0..2) /\\ n \\in 0..3
Init == {init} /\\ n = 0
Next == \\/ p[1] < 2 /\\ p' = <<(p[1] + 1) % 3, p[2]>> /\\ n' = n
        \\/ p[1] = 2 /\\ p' = <<0, (p[2] + 1) % 3>> /\\ n' = (n + 1) % 4
Safe == p /= <<2, 2>>
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// A tuple assigned in `Init`, and one chosen from a Cartesian product.
const INITS: &[&str] = &["p = <<0, 0>>", "p \\in {0} \\X {0, 1}"];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-tuples-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, init: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Pairs.tla"), module(init))?;
    std::fs::write(dir.join("Pairs.cfg"), config)
}

fn symbolic(dir: &Path, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("Pairs.tla"), dir.join("Pairs.cfg"), strategy);
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("Pairs.tla"),
        config: Some(dir.join("Pairs.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

#[test]
fn tuple_counts_agree_with_core() -> Checked {
    let dir = folder("success")?;
    for init in INITS {
        write(&dir.0, init, CONFIG)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{init}: {core}");
        let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{init}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(field(&row, key)?, &number(&core, key)?, "{init}: {key}");
        }
    }
    Ok(())
}

#[test]
fn tuple_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    let config = CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Safe");
    for init in INITS {
        write(&dir.0, init, &config)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "invariant-violation", "{init}: {core}");
        // The search reports the states on the trace, as TLC's depth
        // does; the path search reports its steps.
        let length = core["counterexample"]["trace"]["states"]
            .as_array()
            .ok_or_else(|| format!("no trace in {core}"))?
            .len();
        let path = Strategy::symbolic_path(vec![12], None, PathReceipt::default());
        for (strategy, key, expected) in [
            (Strategy::Symbolic, "depth", length),
            (path, "path_depth", length.saturating_sub(1)),
        ] {
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, Status::Violation, "{init}: {row:?}");
            assert_eq!(field(&row, "trace_validated")?, &Json::from(true), "{init}");
            assert_eq!(field(&row, key)?, &Json::from(expected), "{init}: {key}");
        }
    }
    Ok(())
}

/// Tuples of model values under `SYMMETRY`: the permutations rename each
/// component, also inside a record, so the counts are Core's orbit counts.
#[test]
fn tuples_under_symmetry_agree_with_core() -> Checked {
    let dir = folder("symmetry")?;
    let config = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n\
                  SYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    for (layout, next) in [
        ("q \\in P \\X P", "\\E a, b \\in P : q' = <<a, b>>"),
        (
            "q \\in [t : P \\X P]",
            "\\E a, b \\in P : q' = [t |-> <<a, b>>]",
        ),
    ] {
        let module = format!(
            "---- MODULE Pairs ----\nEXTENDS Naturals, TLC\nCONSTANT P\nVARIABLE q\n\
             Perms == Permutations(P)\nTypeOK == {layout}\nInit == {layout}\nNext == {next}\n====\n"
        );
        std::fs::write(dir.0.join("Pairs.tla"), module)?;
        std::fs::write(dir.0.join("Pairs.cfg"), config)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{layout}: {core}");
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::compiled(4),
        ] {
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, Status::Success, "{layout}: {row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(field(&row, key)?, &number(&core, key)?, "{layout}: {key}");
            }
        }
    }
    Ok(())
}

/// With no explicit layout name the index-only bind must still request
/// value permutations for a tuple or record operand in `TypeOK` (#2035).
#[test]
fn a_configured_symmetric_layout_is_found_by_its_bounds() -> Checked {
    let dir = folder("symmetric-layout")?;
    for (domain, initial, changed) in [
        ("{<<>>, <<0>>}", "<<>>", "<<0>>"),
        (
            "[a: BOOLEAN, b: 0..2]",
            "[a |-> TRUE, b |-> 0]",
            "[a |-> FALSE, b |-> 2]",
        ),
    ] {
        for (value, bad) in [(initial, false), (changed, false), (changed, true)] {
            let module = format!(
                r"---- MODULE Pairs ----
EXTENDS Integers, TLC
CONSTANT P
VARIABLES x, y
Perms == Permutations(P)
TypeOK == x \in {domain} /\ y \in SUBSET P
Init == x = {initial} /\ y = P
Next == x' = {value} /\ y' = y
Safe == x = {initial}
===="
            );
            let config = format!(
                "CONSTANT P = {{p1, p2, p3}}\nINIT Init\nNEXT Next\nINVARIANT TypeOK{}\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
                if bad { " Safe" } else { "" }
            );
            let file = dir.0.join("Pairs.tla");
            let cfg = dir.0.join("Pairs.cfg");
            std::fs::write(&file, module)?;
            std::fs::write(&cfg, config)?;
            let request = CheckRequest::new(file, cfg, Strategy::Symbolic);
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            let row = rows.pop().ok_or("no row")?;
            if bad {
                assert!(
                    matches!(outcome, Outcome::Done(Status::Violation)),
                    "{row:?}"
                );
                assert_eq!(field(&row, "depth")?, &Json::from(2_u64));
                assert_eq!(field(&row, "trace_validated")?, &Json::Bool(true));
            } else {
                assert!(matches!(outcome, Outcome::Done(Status::Success)), "{row:?}");
                let states = if value == initial { 1_u64 } else { 2 };
                for (key, expected) in [
                    ("generated", states + 1),
                    ("distinct", states),
                    ("depth", states),
                ] {
                    assert_eq!(field(&row, key)?, &Json::from(expected), "{row:?}");
                }
            }
        }
    }
    Ok(())
}

/// A tuple of a model value and a number, stepped by both. The model value
/// takes three of its field's four codes, and the fourth must not decide
/// whether the action is symmetric. The counts are the pinned TLC's, as in
/// the `symbolic-symmetry` corpus.
#[test]
fn a_symmetric_tuple_action_is_counted() -> Checked {
    let dir = folder("second-component")?;
    std::fs::write(
        dir.0.join("Pairs.tla"),
        "---- MODULE Pairs ----\nEXTENDS Naturals, TLC\nCONSTANT P\nVARIABLE q\n\
         Perms == Permutations(P)\nTypeOK == q \\in P \\X {1, 2}\nInit == q \\in P \\X {1, 2}\n\
         Next == \\E a \\in P : q' = <<a, 3 - q[2]>>\n====\n",
    )?;
    std::fs::write(
        dir.0.join("Pairs.cfg"),
        "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n\
         SYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
    )?;
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::compiled(4),
    ] {
        let (status, row) = symbolic(&dir.0, strategy)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(field(&row, "distinct")?, &Json::from(2_i64));
        assert_eq!(field(&row, "generated")?, &Json::from(12_i64));
        assert_eq!(field(&row, "depth")?, &Json::from(1_i64));
    }
    Ok(())
}

fn product_path(file: &Path, compat_tlc: bool, expected: Status) -> Checked {
    let path = Strategy::symbolic_path(vec![0, 2], None, PathReceipt::default());
    let mut request = CheckRequest::new(file.into(), file.with_extension("cfg"), path);
    request.compat_tlc = compat_tlc;
    request.proof_key = ProofKey::None;
    let mut rows = Vec::new();
    let Outcome::Done(status) = symbolic::check(&request, &mut |row| rows.push(row.clone()))?
    else {
        return Err("no path verdict".into());
    };
    let row = rows.pop().ok_or("no row")?;
    assert_eq!(status, expected, "{}: {row:?}", file.display());
    if status == Status::Violation {
        crate::symbolic_golden::evaluation(status, &row, 76, true);
    }
    if status != Status::Success {
        assert_eq!(
            field(&row, "reason")?.as_str(),
            Some("Cartesian product membership of a non-tuple"),
            "{row:?}"
        );
    }
    Ok(())
}

#[test]
fn integer_functions_project_sets_under_the_guard_of_each_key() -> Checked {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/product-receivers/specifications/FunctionMember/FunctionMember.tla");
    product_path(&file, false, Status::Success)?;
    product_path(&file, true, Status::Unsupported)?;

    let dir = folder("integer-function")?;
    let module = dir.0.join("Pairs.tla");
    let cfg = module.with_extension("cfg");
    std::fs::write(&cfg, format!("{CONFIG}INVARIANT Test\n"))?;
    // Two and three values exercise a full encoding and one with a spare code.
    for (last, test, exits) in [
        (1, r"x=0 \/ x \notin [i \in {x} |-> p][x]", [0, 76]),
        (2, r"x=0 \/ x \notin [i \in {x} |-> p][x]", [0, 76]),
        (2, r"x=0 \/ x \notin [i \in 1..x |-> p][x]", [0, 76]),
        (2, r"x=0 \/ x \in [i \in 1..x |-> {i}][x+1]", [76, 76]),
        (
            2,
            r"x \in [i \in {x} |-> {IF i=x THEN i ELSE 1 \div (x-x)}][x]",
            [0, 0],
        ),
        (
            2,
            r"x=0 \/ x \in [i \in {x} |-> {1 \div (i-x)}][x]",
            [76, 76],
        ),
    ] {
        std::fs::write(
            &module,
            format!(
                r"---- MODULE Pairs ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..{last}
Init == x=0
Next == x<{last} /\ x'=x+1
Test == LET p == ((x..(x-1)) \X (x..x)) IN {test}
====
"
            ),
        )?;
        for (compat, exit) in [false, true].into_iter().zip(exits) {
            let path = Strategy::symbolic_path(vec![4], None, PathReceipt::default());
            let mut request = CheckRequest::new(module.clone(), cfg.clone(), path);
            request.type_invariant = Some("TypeOK".to_owned());
            request.compat_tlc = compat;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            let (Outcome::Done(status), [row]) = (outcome, rows.as_slice()) else {
                return Err(format!("{test}: {rows:?}").into());
            };
            if exit == 0 {
                assert_eq!(status, Status::Success, "{test}: {row:?}");
            } else {
                crate::symbolic_golden::evaluation(status, row, exit, true);
                assert_eq!(field(row, "depth")?, &Json::from(2_i64));
                assert_eq!(field(row, "tlc_code")?, &Json::from(2111_i64));
            }
        }
    }
    Ok(())
}

/// The pinned TLC goldens have exit 75 on the first membership test.
/// D-062 permits the empty-set answer only in the default profile.
#[test]
fn projected_empty_products_keep_their_tuple_check() -> Checked {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/product-receivers/specifications");
    for name in ["ExceptMember", "MakeFcnMember", "AppendMember"] {
        let file = root.join(name).join(format!("{name}.tla"));
        product_path(&file, false, Status::Success)?;
        product_path(&file, true, Status::Unsupported)?;
    }
    Ok(())
}

/// Only the selected branch demands a tuple, and only when membership
/// is actually tested. A plain empty set imposes no such requirement.
#[test]
fn a_selected_product_checks_only_the_reached_candidate() -> Checked {
    let dir = folder("selected")?;
    let file = dir.0.join("Selected.tla");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    for (candidate, expected) in [("<<x, x>>", Status::Success), ("x", Status::Violation)] {
        std::fs::write(
            &file,
            format!(
                r"---- MODULE Selected ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1-x
S == IF x = 1 THEN {{}} \X {{x}} ELSE {{}}
Inv == IF x = 0 THEN x \notin S ELSE {candidate} \notin S
====
"
            ),
        )?;
        product_path(&file, true, expected)?;
    }
    Ok(())
}

#[test]
fn a_function_on_one_to_n_is_a_tuple_in_a_product() -> Checked {
    let models = ["OrdinaryProductFunctionMember"];
    crate::symbolic_golden::search_matches_tlc("product-operations", &models)?;
    crate::symbolic_golden::paths_match_tlc("product-operations", &models)
}

#[test]
fn a_function_leaving_a_product_has_a_validated_trace() -> Checked {
    let dir = folder("function-product")?;
    std::fs::write(
        dir.0.join("Pairs.tla"),
        r"---- MODULE Pairs ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..2
Init == x = 0
Next == x < 2 /\ x' = x + 1
Safe == [i \in 1..2 |-> x] \in ((0..2) \X (0..1))
====",
    )?;
    std::fs::write(dir.0.join("Pairs.cfg"), format!("{CONFIG}INVARIANT Safe\n"))?;
    for (strategy, key, depth) in [
        (Strategy::Symbolic, "depth", 3_u64),
        (Strategy::compiled(1), "depth", 3),
        (
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
            "path_depth",
            2,
        ),
    ] {
        let (status, row) = symbolic(&dir.0, strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(field(&row, key)?, &Json::from(depth), "{row:?}");
        assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
        assert_eq!(
            field(&row, "ending")?.get("name"),
            Some(&Json::from("Safe"))
        );
    }
    Ok(())
}

/// TLC checks the first factor before finding the second is empty.
/// The default answers non-membership for either empty product (D-062).
#[test]
fn empty_product_component_order_follows_the_profile() -> Checked {
    let dir = folder("empty-axis")?;
    let file = dir.0.join("Order.tla");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
    )?;
    for (axes, expected) in [
        (r"BOOLEAN \X {}", Status::Unsupported),
        (r"{} \X BOOLEAN", Status::Success),
    ] {
        std::fs::write(
            &file,
            format!(
                r"---- MODULE Order ----
EXTENDS Integers
VARIABLE x
Init == x = 0
TypeInvariant == x \in 0..1
Next == x' = 1-x
Inv == [i \in 1..2 |-> x] \notin ({axes})
===="
            ),
        )?;
        for (compat, status) in [(false, Status::Success), (true, expected)] {
            let mut request =
                CheckRequest::new(file.clone(), file.with_extension("cfg"), Strategy::Symbolic);
            request.compat_tlc = compat;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert_eq!(outcome, Outcome::Done(status), "{axes}: {rows:?}");
            if status == Status::Unsupported {
                let row = rows.last().ok_or("no row")?;
                assert_eq!(
                    field(row, "reason")?,
                    &Json::from("incomparable finite values")
                );
            }
        }
    }
    Ok(())
}

/// In the declared layout there are nonempty products, but only x=0
/// is reached. Reaching x=1 instead must expose the component error.
#[test]
fn a_product_can_be_empty_only_on_the_reachable_path() -> Checked {
    let dir = folder("empty-product-path")?;
    let file = dir.0.join("Order.tla");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let module = |next: &str, axes: &str| {
        format!(
            r"---- MODULE Order ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..10
Init == x = 0
Next == {next}
Inv == [i \in 1..2 |-> x] \notin ({axes})
===="
        )
    };
    for (axes, fails_first) in [(r"BOOLEAN \X (1..x)", true), (r"(1..x) \X BOOLEAN", false)] {
        for (next, reaches_bad) in [("UNCHANGED x", false), ("x' = 1", true)] {
            std::fs::write(&file, module(next, axes))?;
            for compat in [false, true] {
                let mut request = CheckRequest::new(
                    file.clone(),
                    file.with_extension("cfg"),
                    Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
                );
                request.compat_tlc = compat;
                let mut rows = Vec::new();
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let expected = if compat && fails_first {
                    // The unverified initial comparison still refuses.
                    Status::Unsupported
                } else if reaches_bad {
                    let row = rows.last().ok_or("missing evaluation error")?;
                    assert_eq!(field(row, "verdict")?, &Json::from("evaluation-error"));
                    assert_eq!(field(row, "tlc_exit_status")?, &Json::from(76_u64));
                    assert_eq!(field(row, "trace_validated")?, &Json::from(true));
                    Status::Violation
                } else {
                    Status::Success
                };
                assert_eq!(
                    outcome,
                    Outcome::Done(expected),
                    "{axes} {next} {compat} {rows:?}"
                );
            }
        }
    }
    let mutant = module("UNCHANGED x", r"(1..x) \X BOOLEAN").replace(r"\notin", r"\in");
    std::fs::write(&file, mutant)?;
    let request = CheckRequest::new(
        file.clone(),
        file.with_extension("cfg"),
        Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
    );
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
    let row = rows.last().ok_or("no row")?;
    assert_eq!(field(row, "trace_validated")?, &Json::from(true));
    Ok(())
}

#[test]
fn sequence_positions_preserve_the_set_and_its_tuple_requirement() -> Checked {
    let dir = folder("set-position")?;
    let module = dir.0.join("Member.tla");
    let config = module.with_extension("cfg");
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    for (inv, exits) in [
        (r"x=0 \/ x \notin Append(<<x>>,p)[2]", [0, 76]),
        (r"x=0 \/ x \notin <<p>>[1]", [0, 76]),
        (r"x=0 \/ x \notin Head(Append(<<>>,p))", [0, 76]),
        (r"x \notin Append(<<>>, {})[1]", [0, 0]),
        (r"<<x,x>> \in Append(<<>>, {x} \X {x})[1]", [0, 0]),
        (r"x=0 \/ x \in Append(<<>>, {1 \div (x-x)})[1]", [76, 76]),
    ] {
        std::fs::write(
            &module,
            format!(
                r"---- MODULE Member ----
EXTENDS Integers, Sequences
VARIABLE x
TypeInvariant == x \in 0..2
Init == x=0
Next == x<2 /\ x'=x+1
Inv == LET p == ((x..(x-1)) \X (x..x)) IN {inv}
====
"
            ),
        )?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            for (compat, exit) in [false, true].into_iter().zip(exits) {
                let mut request =
                    CheckRequest::new(module.clone(), config.clone(), strategy.clone());
                request.compat_tlc = compat;
                let mut rows = Vec::new();
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let (Outcome::Done(status), [row]) = (outcome, rows.as_slice()) else {
                    return Err(format!("{inv}: {rows:?}").into());
                };
                if exit == 0 {
                    assert_eq!(status, Status::Success, "{inv}: {row:?}");
                } else {
                    crate::symbolic_golden::evaluation(status, row, exit, true);
                    assert_eq!(field(row, "depth")?, &Json::from(2_i64));
                    assert_eq!(field(row, "tlc_code")?, &Json::from(2111_i64));
                }
            }
        }
    }
    Ok(())
}
