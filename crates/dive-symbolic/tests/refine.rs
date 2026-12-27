//! Set-domain refinement: growth passes, warm and cold revisions, refined
//! rechecks.
//!
//! The expected values are the Python engine's on the same sessions
//! (`test_fragment.py`'s `check_refined_domains`, `check_refined_edits` and
//! the `--refine-domains` half of `check_layer_edits`).

use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use dive_ir::{ExprId, Ir};
use dive_symbolic::{
    Error, Flow, InputFormat, Limits, Mode, NamedExpr, Options, Session, Status, SymbolicInput,
    refine,
};
use serde_json::{Value, json};

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
    let module = source
        .split_whitespace()
        .nth(2)
        .ok_or("a module without a name")?;
    let analysis = dive_sema::analyze_source(
        &format!("{module}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    Ok(Arc::new(
        dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?,
    ))
}

fn body(ir: &Ir, name: &str) -> Outcome<ExprId> {
    ir.root_def(name)
        .map(|def| ir.def(def).body)
        .ok_or_else(|| format!("no {name}"))
}

/// One revision: a module and the operators its configuration names.
#[derive(Clone, Copy)]
struct Revision<'a> {
    module: &'a str,
    init: &'a str,
    next: &'a str,
    constraint: &'a str,
    invariants: &'a [&'a str],
    deadlock: bool,
}

fn document(revision: &Revision<'_>) -> Outcome<SymbolicInput> {
    let ir = lower(revision.module)?;
    let invariants = revision
        .invariants
        .iter()
        .map(|name| {
            Ok(NamedExpr {
                name: (*name).to_owned(),
                expr: body(&ir, name)?,
            })
        })
        .collect::<Outcome<Vec<_>>>()?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: revision.deadlock,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: vec![body(&ir, revision.constraint)?],
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, revision.init)?,
        invariants,
        next: body(&ir, revision.next)?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: None,
        ir,
    })
}

/// One row of a session, with whether it found a counterexample candidate.
struct Checked {
    row: Value,
    keys: Vec<String>,
    found: bool,
    flow: Flow,
}

/// The rows of one refined session, as `--refine-domains` with each later
/// revision given by `--recheck` checks them; `trace_file` as `--trace`.
/// The session ends at the first row that stops it.
/// The wall time after which a test session is canceled.
const PASS_LIMIT: Duration = Duration::from_secs(10);

fn session(revisions: &[Revision<'_>], trace_file: bool) -> Outcome<Vec<Checked>> {
    session_with(revisions, trace_file, false)
}

/// [`session`] under options that keep a layout escape a refusal: one
/// partition needs the declared layout, so no inferred layout is searched.
fn refusing(revisions: &[Revision<'_>]) -> Outcome<Vec<Checked>> {
    session_with(revisions, false, true)
}

fn session_with(
    revisions: &[Revision<'_>],
    trace_file: bool,
    single_partition: bool,
) -> Outcome<Vec<Checked>> {
    let mut options = Options::default();
    options.single_partition = single_partition;
    options.refine_domains = true;
    options.keep_refined_layers = revisions.len() > 1;
    options.trace_file = trace_file;
    // Each session here takes well under a second; one that loops, as one
    // that keeps a stale manager between passes does, is canceled.
    let started = Instant::now();
    let limits = Limits::default().with_cancel(Arc::new(move || started.elapsed() > PASS_LIMIT));
    let mut session = Session::new(limits);
    let mut rows = Vec::new();
    for revision in revisions {
        let doc = document(revision)?;
        let step = session.step(&doc, &options).map_err(text)?;
        let dumped = step.row.dumps().map_err(text)?;
        let row: Value = serde_json::from_str(&dumped).map_err(|error| error.to_string())?;
        let keys = step.row.iter().map(|(key, _)| key.to_owned()).collect();
        let flow = step.flow;
        rows.push(Checked {
            row,
            keys,
            found: step.finding.is_some(),
            flow,
        });
        if flow != Flow::Continue {
            break;
        }
    }
    Ok(rows)
}

fn field<'a>(row: &'a Value, key: &str) -> &'a Value {
    row.get(key).unwrap_or(&Value::Null)
}

fn fields(row: &Value, keys: &[&str]) -> Value {
    Value::Array(keys.iter().map(|key| field(row, key).clone()).collect())
}

const MAIL: &str = r#"---- MODULE Mail ----
EXTENDS Naturals, FiniteSets
VARIABLES mail, step
Letter == [key : 0..299, body : {"v"}]
TypeInvariant == /\ mail \subseteq Letter /\ step \in 0..2
Message(k) == [key |-> k, body |-> "v"]
Init == /\ mail = {Message(0)} /\ step = 0
Next == \/ /\ step < 2
           /\ LET k == step + 1 IN mail' = mail \cup {Message(k)}
           /\ step' = step + 1
        \/ /\ step = 2 /\ UNCHANGED <<mail, step>>
Small == Cardinality(mail) <= 2
Safe == Message(2) \notin mail
Repeated == Next \/ Next \/ UNCHANGED <<mail, step>>
NoZero == Message(0) \notin mail
Escapes == /\ mail' = {Message(300)} /\ UNCHANGED step
====
"#;

const SHIFTED: &str = r#"---- MODULE Shifted ----
EXTENDS Naturals, FiniteSets
VARIABLES mail, step
Letter == [key : 300..599, body : {"v"}]
TypeInvariant == /\ mail \subseteq Letter /\ step \in 0..2
Message(k) == [key |-> k, body |-> "v"]
Init == /\ mail = {Message(300)} /\ step = 0
Next == \/ /\ step < 2
           /\ LET k == step + 301 IN mail' = mail \cup {Message(k)}
           /\ step' = step + 1
        \/ /\ step = 2 /\ UNCHANGED <<mail, step>>
Small == Cardinality(mail) <= 2
====
"#;

fn mail<'a>(next: &'a str, invariants: &'a [&'a str]) -> Revision<'a> {
    Revision {
        module: MAIL,
        init: "Init",
        next,
        constraint: "Small",
        invariants,
        deadlock: true,
    }
}

const TYPE: &[&str] = &["TypeInvariant"];
const SAFE: &[&str] = &["TypeInvariant", "Safe"];

#[test]
fn a_pass_grows_the_domain_until_the_closure_holds() -> Outcome<()> {
    let rows = session(&[mail("Next", TYPE)], false)?;
    let [
        Checked {
            row, keys, found, ..
        },
    ] = rows.as_slice()
    else {
        return Err("one row".to_owned());
    };
    assert!(!found);
    // Init needs Message(0); each later layer emits the next message.
    assert_eq!(
        fields(
            row,
            &[
                "verdict",
                "distinct",
                "generated",
                "depth",
                "reused",
                "refinement_rounds",
                "learned_members",
                "initial_hint_members"
            ]
        ),
        json!(["success", 2, 3, 2, false, 4, 3, 0])
    );
    assert_eq!(
        keys,
        &[
            "verdict",
            "distinct",
            "generated",
            "depth",
            "reused",
            "reachable_bdd_nodes",
            "invariants",
            "format",
            "module",
            "config",
            "seconds",
            "refinement_rounds",
            "learned_members",
            "initial_hint_members"
        ]
    );
    Ok(())
}

/// The second increment violates Small. Its emissions nevertheless
/// contribute to generated counts and must still satisfy Safe.
#[test]
fn repeated_emissions_are_checked_before_the_state_constraint() -> Outcome<()> {
    for threads in [1, 4] {
        let mut options = Options::default();
        options.refine_domains = true;
        options.image_threads = threads;
        for (invariants, violated) in [(TYPE, false), (SAFE, true)] {
            let doc = document(&mail("Repeated", invariants))?;
            let result = Session::new(Limits::default())
                .step(&doc, &options)
                .map_err(text)?;
            let row: Value = serde_json::from_str(&result.row.dumps().map_err(text)?)
                .map_err(|error| error.to_string())?;
            assert_eq!(result.finding.is_some(), violated);
            if violated {
                assert_eq!(row["ending"]["name"], "Safe");
                assert_eq!(row["depth"], 3);
            } else {
                assert_eq!(
                    fields(&row, &["verdict", "generated", "distinct", "depth"]),
                    json!(["success", 7, 2, 2])
                );
            }
        }
    }
    Ok(())
}

/// The row of one revision, whether it found a counterexample, and how many
/// passes started from the layers of the pass before.
fn passes(revision: &Revision<'_>, restart: bool) -> Outcome<(String, bool, usize)> {
    let mut options = Options::default();
    options.refine_domains = true;
    options.restart_refinement = restart;
    let started = Instant::now();
    let limits = Limits::default().with_cancel(Arc::new(move || started.elapsed() > PASS_LIMIT));
    let mut session = Session::new(limits);
    let step = session.step(&document(revision)?, &options).map_err(text)?;
    let row = step.row.dumps().map_err(text)?;
    let resumed = session.refine_state().resumed;
    Ok((row, step.finding.is_some(), resumed))
}

/// A pass that starts from the closed layers of the pass before gives the row
/// of one that starts from `Init`: the states it keeps hold none of the new
/// members, and the fields after `mail` move up to make room for them.
#[test]
fn a_resumed_pass_gives_the_row_of_a_restarted_one() -> Outcome<()> {
    for invariants in [TYPE, SAFE] {
        let revision = mail("Next", invariants);
        let (row, found, resumed) = passes(&revision, false)?;
        let (expected, violated, restarted) = passes(&revision, true)?;
        assert_eq!((row, found), (expected, violated));
        assert!(resumed > 0, "no pass resumed");
        assert_eq!(restarted, 0);
    }
    Ok(())
}

#[test]
fn a_warm_revision_reuses_the_closure_and_a_witness_ends_the_worker() -> Outcome<()> {
    let base = mail("Next", TYPE);
    let rows = session(&[base, base, mail("Next", SAFE), base], false)?;
    let shape: Vec<Value> = rows
        .iter()
        .map(|checked| {
            fields(
                &checked.row,
                &[
                    "verdict",
                    "reused",
                    "depth",
                    "refinement_rounds",
                    "learned_members",
                    "initial_hint_members",
                ],
            )
        })
        .collect();
    assert_eq!(
        shape,
        [
            json!(["success", false, 2, 4, 3, 0]),
            json!(["success", true, 2, 1, 3, 3]),
            json!(["invariant-violation", false, 3, 1, 3, 3]),
            json!(["success", false, 2, 4, 3, 0]),
        ]
    );
    assert!(rows[2].found && rows[2].flow == Flow::Continue);
    assert_eq!(
        field(&rows[2].row, "ending"),
        &json!({"kind": "invariant", "name": "Safe"})
    );
    for checked in &rows {
        assert!(field(&checked.row, "domain_members").is_null());
    }
    Ok(())
}

#[test]
fn only_the_first_witness_goes_to_the_trace_file() -> Outcome<()> {
    let rows = session(
        &[
            mail("Next", SAFE),
            mail("Next", &["TypeInvariant", "NoZero"]),
        ],
        true,
    )?;
    let [first, second] = rows.as_slice() else {
        return Err("two rows".to_owned());
    };
    assert!(first.found && second.found);
    let head = ["verdict", "depth", "ending", "reused", "trace_validated"];
    let tail = ["format", "module", "config", "seconds"];
    let refinement = [
        "refinement_rounds",
        "learned_members",
        "initial_hint_members",
    ];
    let to_file: Vec<&str> = head
        .into_iter()
        .chain(tail)
        .chain(["trace_file"])
        .chain(refinement)
        .collect();
    assert_eq!(first.keys, to_file);
    let inline: Vec<&str> = head
        .into_iter()
        .chain(["trace"])
        .chain(tail)
        .chain(refinement)
        .collect();
    assert_eq!(second.keys, inline);
    assert_eq!(
        field(&second.row, "ending"),
        &json!({"kind": "invariant", "name": "NoZero"})
    );
    // The worker that found the first witness exited: no hints.
    assert_eq!(field(&second.row, "initial_hint_members"), &json!(0));
    Ok(())
}

#[test]
fn disjoint_hints_are_kept_and_unused() -> Outcome<()> {
    let shifted = Revision {
        module: SHIFTED,
        ..mail("Next", TYPE)
    };
    let rows = session(&[mail("Next", TYPE), shifted], false)?;
    assert_eq!(
        fields(
            &rows[1].row,
            &[
                "verdict",
                "distinct",
                "generated",
                "learned_members",
                "initial_hint_members"
            ]
        ),
        json!(["success", 2, 3, 3, 0])
    );
    Ok(())
}

#[test]
fn an_emission_outside_the_whole_domain_is_refused_with_the_refinement_fields() -> Outcome<()> {
    // After a resident revision the changed relation starts again in a
    // fresh manager with the hints, is refused, and starts once more from
    // nothing; alone the pass is refused once Init has its member.
    let rows = refusing(&[mail("Next", TYPE), mail("Escapes", TYPE)])?;
    let refused = &rows[1];
    assert_eq!(refused.flow, Flow::Stop(Status::Unsupported));
    assert_eq!(
        refused.keys,
        [
            "verdict",
            "reason",
            "module",
            "config",
            "refinement_rounds",
            "learned_members",
            "initial_hint_members",
            "seconds"
        ]
    );
    assert_eq!(
        fields(
            &refused.row,
            &["verdict", "reason", "refinement_rounds", "learned_members"]
        ),
        json!([
            "unsupported",
            "reachable source emits an assignment outside finite layout",
            4,
            1
        ])
    );
    let rows = refusing(&[mail("Escapes", TYPE)])?;
    assert_eq!(
        fields(
            &rows[0].row,
            &["verdict", "reason", "refinement_rounds", "learned_members"]
        ),
        json!([
            "unsupported",
            "reachable source emits an assignment outside finite layout",
            2,
            1
        ])
    );
    Ok(())
}

#[test]
fn refinement_supports_reachability_only() -> Outcome<()> {
    let doc = document(&mail("Next", TYPE))?;
    for change in [
        |options: &mut Options| options.mode = Mode::ProveInductive,
        |options: &mut Options| options.write_predicate = true,
        |options: &mut Options| options.verify_predicate = Some(Vec::new()),
    ] {
        let mut options = Options::default();
        options.refine_domains = true;
        change(&mut options);
        let error = Session::new(Limits::default())
            .step(&doc, &options)
            .err()
            .ok_or("refined induction ran")?;
        assert_eq!(error.to_string(), refine::REFINE_ONLY);
        assert_eq!(
            refine::REFINE_ONLY,
            "set-domain refinement supports reachability and validated traces"
        );
    }
    Ok(())
}

const REVISIONS: &str = r"---- MODULE Revisions ----
EXTENDS Naturals
VARIABLES x, mail
TypeInvariant == /\ x \in 0..1 /\ mail \subseteq 0..299
Init == /\ x \in 0..1 /\ mail = {0}
Twice == Init \/ Init
Keep == x = 0
Allow == x \in 0..1
Safe == 2 \notin mail
OnlyZero == x = 0
Stay == UNCHANGED <<x, mail>>
Duplicate == Stay \/ Stay
Sink == /\ x = 0 /\ x' = 1 /\ UNCHANGED mail
SinkTwice == Sink \/ Sink
StutterOnZero == /\ x' = 0 /\ UNCHANGED mail
Blocked == /\ x = 1 /\ UNCHANGED <<x, mail>>
Add == /\ mail' = mail \cup {1} /\ UNCHANGED x
Escape == /\ mail' = mail \cup {399} /\ UNCHANGED x
====
";

const EXPANDED: &str = r"---- MODULE Expanded ----
EXTENDS Naturals
VARIABLES x, mail
TypeInvariant == /\ x \in 0..1 /\ mail \subseteq 0..300
Init == /\ x \in 0..1 /\ mail = {0}
Keep == x = 0
Stay == UNCHANGED <<x, mail>>
====
";

fn edit<'a>(
    init: &'a str,
    next: &'a str,
    constraint: &'a str,
    invariants: &'a [&'a str],
) -> Revision<'a> {
    Revision {
        module: REVISIONS,
        init,
        next,
        constraint,
        invariants,
        deadlock: true,
    }
}

fn reused(rows: &[Checked]) -> Vec<Value> {
    rows.iter()
        .map(|checked| field(&checked.row, "reused").clone())
        .collect()
}

#[test]
fn edits_with_the_same_closure_reuse_it_with_their_own_counts() -> Outcome<()> {
    let base = edit("Init", "Stay", "Keep", TYPE);
    let rows = session(
        &[
            base,
            edit("Init", "Stay", "Keep", SAFE),
            edit("Init", "Duplicate", "Keep", TYPE),
            edit("Twice", "Duplicate", "Keep", TYPE),
            edit("Twice", "Duplicate", "Allow", TYPE),
            edit("Init", "Add", "Keep", TYPE),
        ],
        false,
    )?;
    assert_eq!(
        reused(&rows),
        [false, true, true, true, false, false].map(Value::from)
    );
    assert_eq!(field(&rows[5].row, "learned_members"), &json!(2));

    // The admitted x=0 makes x'=0 a self-loop. Sink emits the excluded x=1;
    // its second witness changes only the generated count.
    let rows = session(
        &[
            base,
            edit("Init", "StutterOnZero", "Keep", TYPE),
            edit("Init", "Sink", "Keep", TYPE),
            edit("Init", "SinkTwice", "Keep", TYPE),
        ],
        false,
    )?;
    assert_eq!(reused(&rows), [false, true, false, true].map(Value::from));
    let rows = session(&[base, edit("Init", "Blocked", "Keep", TYPE)], false)?;
    assert!(rows[1].found);
    assert_eq!(
        fields(&rows[1].row, &["verdict", "reused"]),
        json!(["deadlock", false])
    );
    // No admitted predecessor reaches the excluded initial x=1.
    let rows = session(
        &[
            base,
            edit("Init", "Stay", "Keep", &["TypeInvariant", "OnlyZero"]),
        ],
        false,
    )?;
    assert!(rows[1].found);
    assert_eq!(
        fields(&rows[1].row, &["depth", "reused"]),
        json!([1, false])
    );
    Ok(())
}

#[test]
fn deadlock_checking_turned_on_rechecks_the_closure() -> Outcome<()> {
    for (next, found) in [("Sink", false), ("Blocked", true)] {
        let off = Revision {
            deadlock: false,
            ..edit("Init", next, "Keep", TYPE)
        };
        let rows = session(&[off, edit("Init", next, "Keep", TYPE)], false)?;
        assert_eq!(rows[1].found, found, "{next}");
        let expected = if found {
            json!(["deadlock", false])
        } else {
            json!(["success", true])
        };
        assert_eq!(
            fields(&rows[1].row, &["verdict", "reused"]),
            expected,
            "{next}"
        );
    }
    Ok(())
}

#[test]
fn a_wider_domain_starts_from_the_hints_it_shares() -> Outcome<()> {
    let base = edit("Init", "Stay", "Keep", TYPE);
    let rows = refusing(&[base, edit("Init", "Escape", "Keep", TYPE), base])?;
    assert_eq!(rows.len(), 2);
    assert_eq!(
        fields(&rows[1].row, &["verdict", "reason"]),
        json!([
            "unsupported",
            "reachable source emits an assignment outside finite layout"
        ])
    );
    let expanded = Revision {
        module: EXPANDED,
        ..base
    };
    let rows = session(&[base, expanded], false)?;
    assert_eq!(
        fields(&rows[1].row, &["verdict", "reused", "initial_hint_members"]),
        json!(["success", false, 1])
    );
    Ok(())
}

const LAYER_EDITS: &str = r"---- MODULE LayerEdits ----
EXTENDS Integers
VARIABLES x, mail
TypeInvariant == /\ x \in 0..6 /\ mail \subseteq 0..299
Init == /\ x = 0 /\ mail = {0}
Step == /\ x # 5 /\ x' = IF x=0 THEN 1 ELSE IF x=1 THEN 2 ELSE IF x=2 THEN 3 ELSE IF x=3 THEN 4 ELSE 5
Reset == x' = 0
Late == /\ x=3 /\ x'=6
Shortcut == /\ x=1 /\ x'=4
Walk == (Step \/ UNCHANGED x) /\ UNCHANGED mail
Back == Walk \/ (Reset /\ UNCHANGED mail)
Jump == Back \/ (Shortcut /\ UNCHANGED mail)
Grow == Jump \/ (Late /\ UNCHANGED mail)
EmitSix == Walk \/ (x=0 /\ x'=6 /\ UNCHANGED mail)
Keep == x # 6
All == TRUE
Safe == x # 6
BeforeFive == x # 5
====
";

fn layers<'a>(next: &'a str, constraint: &'a str, invariants: &'a [&'a str]) -> Revision<'a> {
    Revision {
        module: LAYER_EDITS,
        init: "Init",
        next,
        constraint,
        invariants,
        deadlock: true,
    }
}

#[test]
fn refined_layer_edits_reuse_closures_and_layers() -> Outcome<()> {
    let revisions: Vec<Revision<'_>> = ["Walk", "Back", "Jump", "Grow", "Back", "Walk"]
        .into_iter()
        .map(|next| layers(next, "All", TYPE))
        .collect();
    let rows = session(&revisions, false)?;
    let shape: Vec<Value> = rows
        .iter()
        .map(|checked| fields(&checked.row, &["distinct", "reused", "reused_layer_images"]))
        .collect();
    // Reset lands in Init, so Back and the last Walk reuse the closure.
    assert_eq!(shape[1][1], json!(true));
    assert_eq!(shape[5][1], json!(true));
    assert_eq!(shape[2][2], json!(4));
    assert_eq!(shape[4][2], json!(1));
    let distinct: Vec<Value> = shape.iter().map(|row| row[0].clone()).collect();
    assert_eq!(distinct, [6, 6, 6, 7, 6, 6].map(Value::from));

    let rows = session(
        &[layers("Walk", "Keep", SAFE), layers("Grow", "Keep", SAFE)],
        false,
    )?;
    assert!(rows[1].found);
    assert_eq!(
        fields(&rows[1].row, &["ending", "depth", "reused_layer_images"]),
        json!([{"kind": "invariant", "name": "Safe"}, 5, 4])
    );
    let rows = session(
        &[
            layers("Walk", "Keep", TYPE),
            layers("EmitSix", "Keep", &["TypeInvariant", "BeforeFive"]),
        ],
        false,
    )?;
    assert!(rows[1].found);
    assert_eq!(
        fields(&rows[1].row, &["ending", "depth", "reused_layer_images"]),
        json!([{"kind": "invariant", "name": "BeforeFive"}, 6, 5])
    );
    Ok(())
}

/// Even when the accepted relation is empty, the rejected step violates Safe.
fn constrained() -> Outcome<SymbolicInput> {
    let mut doc = document(&Revision {
        module: r"---- MODULE Rejected ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1
Disabled == FALSE /\ Next
Stay == x' = 0
Both == Stay \/ Next
Allowed == x' = 0
Admitted == TRUE
Safe == x = 0
====",
        init: "Init",
        next: "Next",
        constraint: "Admitted",
        invariants: &["TypeInvariant", "Safe"],
        deadlock: true,
    })?;
    doc.constraints.clear();
    doc.action_constraints.push(body(&doc.ir, "Allowed")?);
    Ok(doc)
}

fn refuses_action_constraint<T>(outcome: Result<T, Error>) {
    assert!(matches!(outcome, Err(Error::Refusal(reason)) if reason.contains("ACTION_CONSTRAINT")));
}

#[test]
fn rejected_steps_cannot_be_ignored_by_refinement_or_proofs() -> Outcome<()> {
    let doc = constrained()?;
    let mut options = Options::default();
    options.refine_domains = true;
    let step = Session::new(Limits::default())
        .step(&doc, &options)
        .map_err(text)?;
    assert_eq!(step.flow, Flow::Stop(Status::Unsupported));
    assert!(
        step.row
            .dumps()
            .map_err(text)?
            .contains("ACTION_CONSTRAINT")
    );
    for change in [
        |options: &mut Options| options.mode = Mode::ProveInductive,
        |options: &mut Options| {
            options.mode = Mode::PropertyProof {
                property: "Safe".to_owned(),
            }
        },
        |options: &mut Options| options.write_predicate = true,
        |options: &mut Options| options.verify_predicate = Some(Vec::new()),
    ] {
        let mut options = Options::default();
        change(&mut options);
        refuses_action_constraint(Session::new(Limits::default()).step(&doc, &options));
    }
    Ok(())
}

#[test]
fn lower_level_checks_cannot_discard_rejected_steps() -> Outcome<()> {
    use dive_symbolic::{
        bdd::Manager, induction, model::Cx, occupancy, orbit, packed::lower, predicate,
        property::certify, whole,
    };
    let doc = constrained()?;
    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    refuses_action_constraint(whole::bind(&doc, doc.invariants[0].expr, &limits));
    refuses_action_constraint(occupancy::source::admit(&doc, "TypeInvariant"));
    refuses_action_constraint(orbit::prove(&mut manager, &doc, None, &[], &limits));
    let mut empty = doc.clone();
    empty.action_constraints.clear();
    empty.next = body(&doc.ir, "Disabled")?;
    let prior = lower::bind(&mut manager, &empty, Some("TypeInvariant"), &limits).map_err(text)?;
    let mut bound =
        lower::bind(&mut manager, &doc, Some("TypeInvariant"), &limits).map_err(text)?;
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
    );
    assert_eq!(cx.model.effects, prior.model.effects);
    assert!(!dive_symbolic::recheck::same_relation(&mut cx, &prior).map_err(text)?);
    let initial = cx.model.initial.clone();
    refuses_action_constraint(induction::verify(&mut cx, &initial));
    refuses_action_constraint(predicate::step(&mut cx, None));
    refuses_action_constraint(certify::certify(
        &mut cx,
        &initial,
        &certify::Checked::new(),
    ));
    refuses_action_constraint(lower::lower(&mut cx));
    refuses_action_constraint(refine::recheck(&mut cx, None, false));
    Ok(())
}

#[test]
fn rechecks_include_rejected_steps_when_the_accepted_relation_is_unchanged() -> Outcome<()> {
    let mut doc = constrained()?;
    for profile in [dive_symbolic::Profile::Default, dive_symbolic::Profile::Tlc] {
        doc.profile = profile;
        let mut prior = doc.clone();
        prior.invariants.truncate(1);
        let options = Options::default();
        let mut session = Session::new(Limits::default());
        for revision in [&prior, &doc, &prior, &doc] {
            let step = session.step(revision, &options).map_err(text)?;
            let row: Value = serde_json::from_str(&step.row.dumps().map_err(text)?)
                .map_err(|e| e.to_string())?;
            assert_eq!(row["reused"], false);
            if revision.invariants.len() == 2 {
                assert!(step.finding.is_some());
                assert_eq!(row["ending"]["name"], "Safe");
                assert_eq!(row["depth"], 2);
            } else {
                assert_eq!(row["verdict"], "success");
                assert_eq!(row["generated"], 2);
            }
        }

        // Adding or dropping only a rejected witness changes the count.
        prior.next = body(&doc.ir, "Both")?;
        let mut plain = prior.clone();
        plain.next = body(&doc.ir, "Stay")?;
        plain.action_constraints.clear();
        for (refine, keep) in [(false, false), (true, false), (true, true)] {
            let mut other = Options::default();
            other.refine_domains = refine;
            other.keep_refined_layers = keep;
            let mut session = Session::new(Limits::default());
            for (revision, mode, generated) in [
                (&plain, &other, 2),
                (&prior, &options, 3),
                (&plain, &other, 2),
            ] {
                let step = session.step(revision, mode).map_err(text)?;
                let row: Value = serde_json::from_str(&step.row.dumps().map_err(text)?)
                    .map_err(|e| e.to_string())?;
                assert_eq!(row["verdict"], "success");
                assert_eq!(row["distinct"], 1);
                assert_eq!(row["generated"], generated);
                assert_eq!(row["reused"], false);
            }
        }
    }
    Ok(())
}

#[test]
fn refined_sets_cannot_learn_more_than_512_members() -> Outcome<()> {
    let revision = Revision {
        module: r"---- MODULE LargeSet ----
EXTENDS Naturals
VARIABLE mail
TypeInvariant == mail \subseteq 1..513
Init == mail = 1..513
Next == UNCHANGED mail
Small == TRUE
====
",
        ..mail("Next", TYPE)
    };
    let doc = document(&revision)?;
    let mut options = Options::default();
    options.refine_domains = true;
    let mut session = Session::new(Limits::default());
    let Err(error) = session.step(&doc, &options) else {
        return Err("expected a refinement refusal".to_owned());
    };
    assert_eq!(
        error,
        Error::refusal("refined set domains exceed 512 state bits")
    );
    Ok(())
}
