//! Models whose type invariant gives no finite layout are checked over a
//! layout inferred from `Init` (#2025, #2026), and a counter's inferred
//! layout grows with the path bound (#2027). The expected verdicts and
//! counts are those of the pinned TLC.

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

/// Checks the module body `body` with the invariants `invariants`.
fn run(
    name: &str,
    body: &str,
    invariants: &str,
    set: impl FnOnce(&mut CheckRequest),
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    run_with(name, "Naturals", body, invariants, set)
}

fn run_with(
    name: &str,
    modules: &str,
    body: &str,
    invariants: &str,
    set: impl FnOnce(&mut CheckRequest),
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-inferred-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("M.tla"),
        format!("---- MODULE M ----\nEXTENDS {modules}\n{body}\n====\n"),
    )?;
    std::fs::write(
        dir.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\n"),
    )?;
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    set(&mut request);
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()));
    let _ = std::fs::remove_dir_all(&dir);
    let Outcome::Done(status) = outcome? else {
        return Err("no rows".into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn count(row: &Row, key: &str) -> Option<String> {
    row.get(key)
        .and_then(|value| dive_symbolic::pyjson::dumps(value).ok())
}

fn text<'a>(row: &'a Row, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

const NAT_RANGE: &str = "VARIABLE f\nInit == f = [i \\in {1, 2} |-> 0]\nNext == UNCHANGED f\n\
                         TypeOK == f \\in [{1, 2} -> Nat]";
const TOGGLE: &str = "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nSafe == x # 2\n\
                      Bad == x # 1";
const PARTIAL: &str = "VARIABLES d, x\nInit == d = {} /\\ x = 0\n\
                       Next == d' = (IF d = {} THEN {1} ELSE {}) /\\ x' = x\n\
                       TypeInvariant == (d \\in {{1}} \\/ d = {}) /\\ x \\in {0}";
const COUNTER: &str = "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nTypeOK == x \\in Nat";

#[test]
fn an_unusable_type_invariant_is_checked_over_an_inferred_layout() -> Checked {
    for (name, body, invariant, named, states) in [
        ("nat", NAT_RANGE, "TypeOK", false, "1"),
        ("nat-named", NAT_RANGE, "TypeOK", true, "1"),
        ("none", TOGGLE, "Safe", false, "2"),
        ("partial", PARTIAL, "TypeInvariant", false, "2"),
    ] {
        let (status, row) = run(name, body, invariant, |request| {
            request.type_invariant = named.then(|| invariant.to_owned());
        })?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(
            count(&row, "distinct").as_deref(),
            Some(states),
            "{name}: {row:?}"
        );
        assert_eq!(text(&row, "layout"), Some("inferred"), "{name}: {row:?}");
    }
    let (status, row) = run("violated", TOGGLE, "Bad", |_| {})?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(
        text(&row, "verdict"),
        Some("invariant-violation"),
        "{row:?}"
    );
    Ok(())
}

#[test]
fn a_property_proof_infers_a_layout_its_type_invariant_cannot_give() -> Checked {
    let (status, row) = run("proof", NAT_RANGE, "TypeOK", |request| {
        request.type_invariant = Some("TypeOK".to_owned());
        request.mode = symbolic::Mode::PropertyProof {
            property: "TypeOK".to_owned(),
        };
    })?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), Some("inductive-safety"), "{row:?}");
    assert_eq!(text(&row, "layout"), Some("inferred"), "{row:?}");
    Ok(())
}

#[test]
fn property_proofs_ignore_spare_codes_and_check_empty_sequences() -> Checked {
    for (name, init, next, property, depth) in [
        ("singleton", "0", "x", "x \\in Nat", None),
        ("three", "0", "(x + 1) % 3", "x \\in Nat", None),
        ("negative", "0", "0 - 1", "x \\in Nat", Some(2)),
        ("signed", "0", "0 - 1", "x \\in Int", None),
        ("outside", "0", "x", "x \\notin Int", Some(1)),
        ("empty", "<<>>", "x", "x \\in Seq({1})", None),
        ("append", "<<>>", "<<2>>", "x \\in Seq({1})", Some(2)),
    ] {
        let model =
            format!("VARIABLE x\nInit == x = {init}\nNext == x' = {next}\nTypeOK == {property}");
        for named in [false, true] {
            let (status, row) =
                run_with(name, "Integers, Sequences", &model, "TypeOK", |request| {
                    request.type_invariant = named.then(|| "TypeOK".to_owned());
                    request.mode = symbolic::Mode::PropertyProof {
                        property: "TypeOK".to_owned(),
                    };
                })?;
            let context = format!("{name}, named={named}: {row:?}");
            if let Some(depth) = depth {
                assert_eq!(status, Status::Violation, "{context}");
                assert_eq!(count(&row, "depth"), Some(depth.to_string()), "{context}");
                assert_eq!(
                    row.get("trace_validated"),
                    Some(&Json::Bool(true)),
                    "{context}"
                );
            } else {
                assert_eq!(status, Status::Success, "{context}");
                assert_eq!(text(&row, "proof"), Some("inductive-safety"), "{context}");
            }
        }
    }
    Ok(())
}

#[test]
fn a_property_proof_names_fields_that_still_exceed_inferred_bounds() -> Checked {
    let body = "VARIABLE f\nInit == f = [i \\in {1, 2} |-> 0]\n\
                Next == f' = [f EXCEPT ![1] = @ + 1]\n\
                TypeOK == f \\in [{1, 2} -> Nat]\nSafe == f[2] = 0";
    for named in [false, true] {
        let (status, row) = run("escaping", body, "Safe", |request| {
            request.type_invariant = named.then(|| "TypeOK".to_owned());
            request.mode = symbolic::Mode::PropertyProof {
                property: "Safe".to_owned(),
            };
        })?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(
            text(&row, "reason"),
            Some("cannot certify inferred finite layout: enabled assignment leaves bounds for f"),
            "{row:?}"
        );
        assert!(row.get("proof").is_none(), "{row:?}");
    }
    Ok(())
}

/// The corpus `compiled-inferred-layout`: the verdicts and counts are its
/// TLC goldens. Each layout grows past `Init`, so a search that ignored an
/// assignment leaving the layout would report the violation as a success and
/// the deadlock at the initial state.
#[test]
fn the_compiled_search_infers_and_grows_the_layout() -> Checked {
    let cycle = "VARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
                 Next == \\/ x < 3 /\\ x' = x + 1 /\\ y' = y\n\
                 \x20       \\/ x = 3 /\\ x' = 0 /\\ y' = 1 - y\n\
                 TypeInvariant == x \\in Nat /\\ y \\in {0, 1}\nBounded == x <= 3\nBelow == x < 3";
    let stop = "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nBounded == x <= 3";
    let compiled = |request: &mut CheckRequest| request.strategy = Strategy::compiled(1);

    let (status, row) = run("cycle", cycle, "TypeInvariant Bounded", compiled)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(count(&row, "distinct").as_deref(), Some("8"), "{row:?}");
    assert_eq!(text(&row, "layout"), Some("inferred"), "{row:?}");

    for (name, body, invariant, verdict) in [
        ("below", cycle, "Below", "invariant-violation"),
        ("stop", stop, "Bounded", "deadlock"),
    ] {
        let (status, row) = run(name, body, invariant, compiled)?;
        assert_eq!(status, Status::Violation, "{name}: {row:?}");
        assert_eq!(text(&row, "verdict"), Some(verdict), "{name}: {row:?}");
        assert_eq!(text(&row, "layout"), Some("inferred"), "{name}: {row:?}");
    }
    Ok(())
}

/// Each position starts at zero and later stores a message. The layout
/// can store both, but a comparison still needs a defined answer.
const INBOX: &str = r"VARIABLES head, step
Init == step=0 /\ head=[r \in {1,2} |-> 0]
Next == /\ step<2
        /\ head'=[head EXCEPT ![step+1] = [v |-> step+1]]
        /\ step'=step+1
Safe == step \in 0..2
Bad == step<2
Inspect == \A i \in 1..step : head[i].v=i
Compare == head[1]=0";

#[test]
fn a_message_can_replace_an_integer_in_inferred_storage() -> Checked {
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        for (name, expected) in [("Safe", Status::Success), ("Bad", Status::Violation)] {
            let prop = format!("{name}\nCHECK_DEADLOCK FALSE");
            let (status, row) = run("inbox", INBOX, &prop, |request| {
                request.strategy = strategy.clone();
            })?;
            assert_eq!(status, expected, "{row:?}");
            if status == Status::Violation {
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            } else {
                for key in ["generated", "distinct", "depth"] {
                    assert_eq!(count(&row, key).as_deref(), Some("3"), "{row:?}");
                }
            }
        }
    }
    let path = |request: &mut CheckRequest| {
        request.strategy = Strategy::symbolic_path(vec![2], None, symbolic::PathReceipt::default());
    };
    let (status, row) = run("inbox-field", INBOX, "Inspect\nCHECK_DEADLOCK FALSE", path)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), Some("bounded-safe"));
    let (status, row) = run("inbox-kind", INBOX, "Compare\nCHECK_DEADLOCK FALSE", path)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), Some("incomparable finite values"));
    Ok(())
}

#[test]
fn a_counter_is_bounded_by_the_path() -> Checked {
    for bound in [5, 10, 20] {
        let (status, row) = run(&format!("counter-{bound}"), COUNTER, "TypeOK", |request| {
            request.strategy =
                Strategy::symbolic_path(vec![bound], None, symbolic::PathReceipt::default());
        })?;
        assert_eq!(status, Status::Success, "{bound}: {row:?}");
        assert_eq!(
            text(&row, "verdict"),
            Some("bounded-safe"),
            "{bound}: {row:?}"
        );
    }
    Ok(())
}

/// The first layer has only equal pairs. Encoding every pair as a
/// possible source would add more than 256 alternatives to y.
const CORRELATED: &str = r"VARIABLES x, y
Init == x \in 0..16 /\ y = x
Next == \/ x < 17 /\ x' = 17 /\ y' = IF x = y THEN 17 ELSE 17 * x + y
        \/ x = 17 /\ UNCHANGED <<x, y>>
Safe == x = y
Bad == y < 17";

#[test]
fn unreachable_combinations_do_not_expand_the_inferred_layout() -> Checked {
    for path in [false, true] {
        for (goal, expected) in [("Safe", Status::Success), ("Bad", Status::Violation)] {
            let (status, row) = run(
                &format!("correlated-{path}-{goal}"),
                CORRELATED,
                goal,
                |request| {
                    if path {
                        request.strategy = Strategy::symbolic_path(
                            vec![1, 3],
                            None,
                            symbolic::PathReceipt::default(),
                        );
                    }
                },
            )?;
            assert_eq!(status, expected, "{row:?}");
            assert_eq!(text(&row, "layout"), Some("inferred"));
            if expected == Status::Violation {
                assert_eq!(text(&row, "verdict"), Some("invariant-violation"));
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            } else if path {
                assert_eq!(text(&row, "verdict"), Some("bounded-safe"));
            } else {
                assert_eq!(count(&row, "generated").as_deref(), Some("35"));
                assert_eq!(count(&row, "distinct").as_deref(), Some("18"));
                assert_eq!(count(&row, "depth").as_deref(), Some("2"));
            }
        }
    }
    Ok(())
}

/// A check with no declared layout names what the inferred one cannot
/// represent, and where the specification asks for it, not the missing
/// invariant.
#[test]
fn a_failed_inference_reports_its_own_reason_and_location() -> Checked {
    const STEP: &str = "unsupported action guard: StepAngle at line 5, col 9 to line 5, col 24 of \
                        module M";
    const TEXT: &str = "IR standard operator TlcToString at line 5, col 17 to line 5, col 27 of \
                        module M";
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        for (name, next, reason) in [
            ("step", "<<x' = 1 - x>>_x /\\ x' \\in {0, 1}", STEP),
            ("text", "x' = IF ToString(x) = \"0\" THEN 1 ELSE 0", TEXT),
        ] {
            let body = format!("VARIABLE x\nInit == x = 0\nNext == {next}\nSafe == x # 7");
            let name = format!("reason-{name}-{}", strategy.name());
            let modules = "Naturals, TLC";
            let (status, row) = run_with(&name, modules, &body, "Safe", |request| {
                request.strategy = strategy.clone();
            })?;
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
            let expected = format!(
                "{reason} (no configured invariant declares a finite layout, so one was inferred \
                 from Init)"
            );
            assert_eq!(text(&row, "reason"), Some(expected.as_str()), "{name}");
        }
    }
    Ok(())
}

/// The check never needs `t`, so it recovers from the refusal on line 7. The
/// one that ends it, with the same text, is on line 10.
#[test]
fn a_refusal_the_check_recovered_from_is_not_the_location() -> Checked {
    let body = r#"VARIABLES x, y
Init == x = 0 /\ y = 0
Safe == x # 7
Next ==
  \/ /\ (0 + (0 + (0 + (LET t == (1 \div x) + (IF ToString(x) = "0" THEN 1 ELSE 0) IN 0)))) = 0
     /\ x' = 1 - x
     /\ y' = 0
  \/ /\ x' = IF ToString(x) = "0" THEN 1 ELSE 0
     /\ y' = 0"#;
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let name = format!("recovered-{}", strategy.name());
        let (status, row) = run_with(&name, "Naturals, TLC", body, "Safe", |request| {
            request.strategy = strategy.clone();
        })?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        assert_eq!(
            text(&row, "reason"),
            Some(
                "IR standard operator TlcToString at line 10, col 17 to line 10, col 27 of \
                 module M (no configured invariant declares a finite layout, so one was \
                 inferred from Init)"
            ),
            "{name}"
        );
    }
    Ok(())
}

/// `compiled` reads a temporal property after its search. A refusal there has
/// its location too, also when the safety part is answered.
#[test]
fn a_property_over_an_inferred_layout_is_refused_with_its_location() -> Checked {
    let body = "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nSafe == x # 7\n\
                Live == []<>(ToString(x) = \"1\")";
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let name = format!("property-{}", strategy.name());
        let (status, row) = run_with(
            &name,
            "Naturals, TLC",
            body,
            "Safe\nPROPERTY Live",
            |request| request.strategy = strategy.clone(),
        )?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        assert_eq!(
            text(&row, "reason"),
            Some(
                "IR standard operator TlcToString at line 7, col 14 to line 7, col 24 of module M \
                 (no configured invariant declares a finite layout, so one was inferred from Init)"
            ),
            "{name}"
        );
    }
    Ok(())
}

/// The reason a declared layout fails for comes first: it is about the user's
/// own declaration. The one of the inferred layout follows, since repairing
/// the declaration does not help there. A name that is not configured stands
/// alone.
#[test]
fn a_declared_layouts_own_refusal_stands() -> Checked {
    let body = "VARIABLE x\nInit == x = 0\nNext == x' = IF ToString(x) = \"0\" THEN 1 ELSE 0\n\
                TypeInvariant == x \\in Nat";
    let modules = "Naturals, TLC";
    for (named, reason) in [
        (
            None,
            "IR standard operator NaturalsNat (the layout inferred from Init was refused too: IR \
             standard operator TlcToString at line 5, col 17 to line 5, col 27 of module M)",
        ),
        (
            Some("Missing"),
            "expected a configured finite layout invariant named Missing",
        ),
    ] {
        let (status, row) = run_with("declared", modules, body, "TypeInvariant", |request| {
            request.type_invariant = named.map(str::to_owned);
        })?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), Some(reason), "{row:?}");
    }
    Ok(())
}

/// The other strategies that infer a layout give both reasons too.
#[test]
fn every_strategy_gives_both_reasons() -> Checked {
    let next = "Next == x' = IF ToString(x) = \"0\" THEN 1 ELSE 0\nTypeInvariant == x \\in Nat";
    let path = Strategy::symbolic_path(vec![3], None, PathReceipt::default());
    for strategy in [Strategy::Symbolic, Strategy::compiled(1), path] {
        for named in [None, Some("TypeInvariant")] {
            let body = format!("VARIABLE x\nInit == x = 0\n{next}");
            let (status, row) =
                run_with("both", "Naturals, TLC", &body, "TypeInvariant", |request| {
                    request.strategy = strategy.clone();
                    request.type_invariant = named.map(str::to_owned);
                })?;
            assert_eq!(status, Status::Unsupported, "{row:?}");
            assert_eq!(
                text(&row, "reason"),
                Some(
                    "IR standard operator NaturalsNat (the layout inferred from Init was refused \
                     too: IR standard operator TlcToString at line 5, col 17 to line 5, col 27 of \
                     module M)"
                ),
                "{}",
                strategy.name()
            );
        }
    }
    Ok(())
}

/// TLC reads the subscript of `<<A>>_v` on every step, a stuttering one
/// included, and stops with an error where it has no value, whatever `A`
/// allows. These were answered while no step satisfied the guard of `A`.
#[test]
fn a_subscript_without_a_value_is_refused_where_the_action_is_disabled() -> Checked {
    let properties = [
        "~[]<><<q # q /\\ q' = <<7, 7>>>>_h",
        "[]<><<q # q /\\ q' = <<7, 7>>>>_h",
        "~[]<><<q = <<1, 1>> /\\ q' = <<>>>>_h",
        "~[]<><<FALSE /\\ q' = q>>_h",
        "~[]<><<q # q /\\ q' = <<7, 7>>>>_<<q, h>>",
    ];
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        for (index, live) in properties.iter().enumerate() {
            let body = format!(
                "VARIABLE q\nInit == q = <<>>\nNext == q' = q\nh == Head(q)\n\
                 Safe == Len(q) < 3\nLive == {live}"
            );
            let name = format!("disabled-{index}-{}", strategy.name());
            let checked = "Safe\nPROPERTY Live\nCHECK_DEADLOCK FALSE";
            let (status, row) =
                run_with(&name, "Integers, Sequences", &body, checked, |request| {
                    request.strategy = strategy.clone();
                })?;
            assert_eq!(status, Status::Unsupported, "{live}: {row:?}");
        }
    }
    Ok(())
}

/// TLC reads the subscript of `<<A>>_v` on every step, a stuttering one
/// included, and then `A` where the subscript changes; it reads the action of
/// `[A]_v` on every step. It stops with an error on each of the `failing`
/// properties, whose step in question is the stuttering one at `<<>>`.
#[test]
fn a_subscript_without_a_value_on_a_stuttering_step_is_refused() -> Checked {
    let failing = [
        "~[]<><<h' = 1>>_h",
        "[]<><<h' = 1>>_h",
        "~[]<><<Len(q)' = 7>>_h",
        "~[]<><<Len(q)' = Len(q)>>_h",
        "~[]<><<q' = <<7, 7>> /\\ q # q>>_h",
        "<>[][t' = t + Head(q)]_q",
        "~<>[][t' = t + Head(q)]_q",
    ];
    let holding = ["~[]<><<t' = t + Head(q)>>_t", "~[]<><<t' = 1 \\div 0>>_t"];
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let check = |index: usize, live: &str| {
            let body = format!(
                "VARIABLE q\nInit == q = <<>>\nNext == q' = q\nh == Head(q)\nt == Len(q)\n\
                 Safe == Len(q) < 3\nLive == {live}"
            );
            let name = format!("subscript-{index}-{}", strategy.name());
            let checked = "Safe\nPROPERTY Live\nCHECK_DEADLOCK FALSE";
            run_with(&name, "Integers, Sequences", &body, checked, |request| {
                request.strategy = strategy.clone();
            })
        };
        for (index, live) in failing.iter().enumerate() {
            let (status, row) = check(index, live)?;
            assert_eq!(status, Status::Unsupported, "{live}: {row:?}");
        }
        for (index, live) in holding.iter().enumerate() {
            let (status, row) = check(100 + index, live)?;
            assert_eq!(status, Status::Success, "{live}: {row:?}");
        }
    }
    Ok(())
}

/// `Init` can assign a variable through an operator parameter. One that reads
/// the variable before any conjunct assigns it is TLC's error 2103, exit 75.
#[test]
fn a_parameter_that_reads_an_unassigned_variable_is_refused() -> Checked {
    for init in ["Is(x, y) /\\ Is(y, 0)", "Is(x, y + 1) /\\ Is(y, 0)"] {
        let body = format!(
            "VARIABLES x, y\nIs(v, n) == v = n\nInit == {init}\n\
             Next == UNCHANGED <<x, y>>\nTypeOK == x \\in 0..2 /\\ y \\in 0..2"
        );
        let (status, row) = run_with("early", "Naturals", &body, "TypeOK", |_| {})?;
        assert_eq!(status, Status::Unsupported, "{init}: {row:?}");
        let reason = text(&row, "reason").unwrap_or_default();
        assert!(reason.contains("unbound state read in Init"), "{reason}");
    }
    Ok(())
}
