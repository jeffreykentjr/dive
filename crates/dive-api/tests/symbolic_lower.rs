//! Lowering a bound source model to the transition form both symbolic
//! backends read.

#![allow(
    clippy::panic,
    reason = "test code: a failed expectation fails the test"
)]

use dive_api::symbolic::{self, InputFormat, Profile};
use dive_symbolic::datum::Datum;
use dive_symbolic::system::{System, Update};
use dive_symbolic::term::{ArithOp, Term};

fn lower(source: &str, cfg: &str) -> Result<System, String> {
    let analysis = dive_api::dive_sema::analyze_source(
        "Lowered.tla",
        source,
        &dive_api::dive_sema::Options::default(),
    );
    let input = symbolic::export(&analysis, cfg, InputFormat::Safety, Profile::Default)
        .unwrap_or_else(|error| panic!("{}", error.message()));
    dive_symbolic::lower::lower(&input).map_err(|unsupported| unsupported.detail)
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn each_disjunct_is_a_branch_with_one_update_per_variable() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..1 /\ y = 0
Next == \/ x = 0 /\ x' = 1 /\ UNCHANGED y
        \/ \E v \in {1, 2} : y' = v /\ UNCHANGED x
Inv == y # 3
====
",
        CFG,
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.vars.len(), 2);
    assert_eq!(system.invariants.len(), 1);
    assert_eq!(system.init.len(), 1);
    assert_eq!(system.init[0].choices.len(), 1);
    let [step] = system.actions.as_slice() else {
        panic!("one action: {:?}", system.actions.len());
    };
    let unchanged: Vec<_> = step
        .branches
        .iter()
        .map(|branch| {
            branch
                .updates
                .iter()
                .map(|update| *update == Update::Unchanged)
                .collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(unchanged, [vec![false, true], vec![true, false]]);
    assert_eq!(step.branches[1].choices.len(), 1);
}

#[test]
fn a_partial_operator_leaves_a_fault_behind() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 2 \div x
Inv == x < 3
====
",
        CFG,
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.actions[0].branches[0].faults.len(), 1);
}

#[test]
fn a_selected_disjunction_still_splits_an_action() {
    let source = r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
B == /\ lbl::(x = 0 \/ x < 2)
     /\ TRUE
Next == Selected /\ x' = x + 1
Inv == x < 2
====
";
    for selected in ["B!lbl", "B!1"] {
        let system = lower(&source.replace("Selected", selected), CFG)
            .unwrap_or_else(|detail| panic!("{selected}: {detail}"));
        assert_eq!(system.actions[0].branches.len(), 2, "{selected}");
    }
}

#[test]
fn except_at_and_cartesian_products_are_lowered() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE f
Init == f = [p \in {1, 2} \X {3} |-> 0]
Next == f' = [f EXCEPT ![<<1, 3>>] = @ + 1]
Inv == f[<<1, 3>>] < 3
====
",
        CFG,
    );
    assert!(system.is_ok(), "{:?}", system.err());
}

#[test]
fn a_partial_operator_under_a_set_map_leaves_a_fault_behind() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE f
Init == f = [p \in {1, 2} |-> 0]
Next == f' = f
Inv == {f[i] : i \in {1, 2}} = {0}
====
",
        CFG,
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.invariants[0].faults.len(), 1);
}

#[test]
fn a_construct_outside_the_fragment_is_refused_by_name() {
    let refused = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Init == x = 0
Next == x' = x
Inv == Sum(x) = 0
====
",
        CFG,
    );
    assert!(
        refused
            .as_ref()
            .is_err_and(|detail| detail.contains("recursi")),
        "{refused:?}"
    );
}

#[test]
fn constant_action_definitions_contribute_one_guard() {
    let source = r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
G == TRUE \/ TRUE
E == \E n \in {1, 2} : TRUE
S == LET unused == x IN TRUE \/ TRUE
Step == x < 2 /\ x' = x + 1
Next == Guard /\ Step
Inv == x <= 2
====
";
    for (guard, expected) in [
        ("G", 1),
        ("(LET m == G IN m)", 1),
        ("(LET m == E IN m)", 1),
        ("(LET m == TRUE \\/ TRUE IN m)", 2),
        ("S", 2),
        ("(LET m == S IN m)", 2),
    ] {
        let system = lower(&source.replace("Guard", guard), CFG)
            .unwrap_or_else(|detail| panic!("{guard}: {detail}"));
        let branches = &system.actions[0].branches;
        assert_eq!(branches.len(), expected, "{guard}");
        assert!(branches.iter().all(|b| b.choices.is_empty()), "{guard}");
    }
}

#[test]
fn configured_guards_split_only_before_the_final_assignment() {
    let source = r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
CONSTANT K
G == TRUE \/ TRUE
Init == K /\ x = 0 /\ K
Next == K /\ x' = x + 1 /\ K
Inv == x >= 0
====
";
    let cfg = format!("{CFG}CONSTANT K <- G\n");
    for declaration in ["CONSTANT K", "K == FALSE"] {
        let system = lower(&source.replace("CONSTANT K", declaration), &cfg)
            .unwrap_or_else(|detail| panic!("{detail}"));
        assert_eq!(system.init.len(), 2, "{declaration}");
        assert_eq!(system.actions[0].branches.len(), 2, "{declaration}");
    }
}

#[test]
fn a_cycle_in_a_walked_guard_is_a_named_refusal() -> Result<(), String> {
    let source = r"---- MODULE Lowered ----
VARIABLE x
CONSTANT K
G == TRUE \/ K
Init == x = 0
Next == K /\ x' = x
Inv == x = 0
====
";
    let analysis = dive_api::dive_sema::analyze_source(
        "Lowered.tla",
        source,
        &dive_api::dive_sema::Options::default(),
    );
    // Start with a valid bound document, then supply the action-walk
    // metadata directly so the test does not depend on binder rejection.
    let mut input = symbolic::export(
        &analysis,
        &format!("{CFG}CONSTANT K = TRUE\n"),
        InputFormat::Safety,
        Profile::Default,
    )
    .map_err(|error| error.message().to_string())?;
    let ir = &input.ir;
    let target = ir.root_def("G").ok_or("missing G")?;
    let decl = *ir.consts().first().ok_or("missing K")?;
    let k = ir.decl(decl).constant.ok_or("unbound K")?;
    input.ir = ir.with_walked_replacements(&[(k, target)], &[]).into();
    let Err(error) = dive_symbolic::lower::lower(&input) else {
        panic!("a cyclic guard has no finite expansion");
    };
    assert_eq!(error.detail, "recursive configured guard");
    Ok(())
}

#[test]
fn an_indexed_replacement_walks_the_selected_entry_only_in_next() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLES x, y
CONSTANT K
F == [k \in 0..2 |-> \E i \in 0..k : i <= k]
Init == K[0] /\ x = 0 /\ y = 0
Next == x' = x+1 /\ K[x'] /\ y' = x /\ K[y']
Inv == x >= 0
====
",
        &format!("{CFG}CONSTANT K <- F\n"),
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.init.len(), 1);
    assert_eq!(system.init[0].choices, [] as [_; 0]);
    let branch = &system.actions[0].branches[0];
    assert_eq!(branch.choices.len(), 1);
    assert!(branch.faults.iter().any(|f| f.after == 0));
}

#[test]
fn except_at_belongs_to_the_update_it_is_written_in() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLES f, g
Init == f = [i \in 1..2 |-> 10 * i] /\ g = [i \in 1..2 |-> i]
Next == UNCHANGED <<f, g>>
At == [f EXCEPT ![1] = LET G(n) == @ + n IN [g EXCEPT ![2] = G(@)][2]][1] = 12
Written == [f EXCEPT ![1] = [g EXCEPT ![2] = f[1] + g[2]][2]][1] = 12
====
",
        "INIT Init\nNEXT Next\nINVARIANTS At Written\n",
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.invariants[0].holds, system.invariants[1].holds);
    let primed = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..2 |-> i]
Next == f' = f /\ [f EXCEPT ![1] = (@ + 0)'][1] = 1
Inv == TRUE
====
",
        CFG,
    );
    assert_eq!(
        primed.err().as_deref(),
        Some("a prime around an `@` bound outside it")
    );
}

#[test]
fn division_rounds_down_in_both_modules() {
    for module in ["Naturals", "Integers"] {
        let source = format!(
            "---- MODULE Lowered ----\nEXTENDS {module}\nVARIABLE x\nInit == x = 0\n\
             Next == UNCHANGED x\nInv == (x - 1) \\div 5 = 0\n====\n"
        );
        let system = lower(&source, CFG).unwrap_or_else(|detail| panic!("{module}: {detail}"));
        let Some(Term::Eq(quotient, _)) = system.terms.get(system.invariants[0].holds) else {
            panic!("{module}: no equation");
        };
        assert!(
            matches!(
                system.terms.get(*quotient),
                Some(Term::Arith(ArithOp::Div, _))
            ),
            "{module}"
        );
    }
}

/// The branches of `Next == Guard /\ x' = 1 - x`.
fn guarded(definitions: &str, guard: &str) -> System {
    let source = format!(
        "---- MODULE Lowered ----\nEXTENDS Integers\nVARIABLE x\n{definitions}\n\
         Init == x = 0\nNext == {guard} /\\ x' = 1 - x\nInv == x < 2\n====\n"
    );
    lower(&source, CFG).unwrap_or_else(|detail| panic!("{guard}: {detail}"))
}

#[test]
fn a_guard_that_applies_a_selected_function_walks_its_body() {
    const BODY: &str = r"[k \in 0..1 |-> k = 0 \/ x = k]";
    for (definitions, guard, branches) in [
        (format!("F == {BODY}"), "F[x]", 2),
        (format!("F == [a |-> {BODY}, b |-> 0]"), "F.a[x]", 2),
        (format!("F == [c |-> [a |-> {BODY}]]"), "F.c.a[x]", 2),
        (format!("F == [j \\in 0..1 |-> {BODY}]"), "F[0][x]", 2),
        (format!("F == <<{BODY}, {BODY}>>"), "F[x + 1][x]", 4),
        (format!("F(z) == [a |-> {BODY}]"), "F(x).a[x]", 2),
        (
            format!("Use(r) == r.a[x]\nF == [a |-> {BODY}]"),
            "Use(F)",
            2,
        ),
        (
            String::new(),
            format!("(LET f == {BODY} IN f[x])").as_str(),
            2,
        ),
        // The updated entry is one more branch.
        (format!("F == {BODY}"), "[F EXCEPT ![0] = FALSE][x]", 3),
        // A function computed at start-up holds Booleans.
        (
            r"F == [k \in 0..1 |-> k = 0 \/ k < 2]".to_owned(),
            "F[x]",
            1,
        ),
        // A field that is no function is one Boolean.
        (r"F == [a |-> x = 0 \/ x = 1]".to_owned(), "F.a", 1),
    ] {
        let system = guarded(&definitions, guard);
        assert_eq!(
            system.actions[0].branches.len(),
            branches,
            "{definitions} | {guard}"
        );
    }
}

#[test]
fn only_the_applied_entry_of_a_selected_function_can_fail() {
    // Reading every entry would raise a fault over the domain, as a quantifier.
    let system = guarded(
        r"F == [a |-> [k \in 1..2 |-> IF k = 2 THEN 1 \div (k - 2) = 0 ELSE x = x]]",
        "F.a[1]",
    );
    let faults: Vec<_> = system.actions[0]
        .branches
        .iter()
        .flat_map(|branch| &branch.faults)
        .collect();
    assert_ne!(faults.len(), 0);
    for fault in faults {
        let conditions = match system.terms.get(fault.when) {
            Some(Term::And(items)) => items.clone(),
            _ => vec![fault.when],
        };
        assert!(
            !conditions
                .iter()
                .any(|at| matches!(system.terms.get(*at), Some(Term::Quant { .. }))),
            "a fault over every entry"
        );
    }
    // Another field is still built, as TLC builds the whole record.
    let system = guarded(
        r"F == [a |-> [k \in 1..2 |-> x = x], b |-> 1 \div x]",
        "F.a[1]",
    );
    assert_eq!(system.actions[0].branches[0].faults.len(), 2);
}

#[test]
fn a_walked_forall_reads_its_first_member_then_the_others_from_the_last() {
    let system = guarded("", r"(\A m \in {0, 1, 3} : 6 \div (m - 1) # 3)");
    let read: Vec<_> = system.actions[0].branches[0]
        .faults
        .iter()
        .filter_map(|fault| {
            let mut at = fault.when;
            // The divisor `m - 1` of the last condition of the fault. The
            // fault for building the domain has none.
            loop {
                match system.terms.get(at) {
                    Some(Term::And(items)) => at = items[items.len() - 1],
                    Some(Term::Eq(divisor, _)) => at = *divisor,
                    Some(Term::Arith(_, operands)) => at = operands[0],
                    Some(Term::Const(Datum::Int(member))) => return Some(member.to_string()),
                    _ => return None,
                }
            }
        })
        .collect();
    assert_eq!(read, ["0", "3", "1"]);
}

#[test]
fn a_let_definition_used_as_an_action_splits_the_step() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == LET I == x = 0 \/ x = 1 IN I
Next == LET A == x = 0 \/ x >= 0
            E == \E i \in {1, 2} : x' = i
        IN x < 2 /\ A /\ E
Inv == x < 3
====
",
        CFG,
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.init.len(), 2);
    let branches = &system.actions[0].branches;
    assert_eq!(branches.len(), 2);
    assert!(branches.iter().all(|branch| branch.choices.len() == 1));
}

#[test]
fn forwarded_operators_capture_their_definition_and_take_the_callers_arguments() {
    let source = r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Run(Op(_), v) == Op(v + 1)
Forward(F(_), w) == Run(F, w)
Step(k) == LET Move(y) == x' = y + k
               Value(y) == y + k
           IN \/ Forward(Move, x)
              \/ Forward(LAMBDA y : x' = y + k, x)
              \/ x' = Forward(Value, x)
              \/ x' = Forward(LAMBDA y : y + k, x)
Next == Step(2) \/ x' = (x + 1) + 2
Inv == x >= 0
====
";
    let system = lower(source, CFG).unwrap_or_else(|detail| panic!("{detail}"));
    let branches = &system.actions[0].branches;
    assert_eq!(branches.len(), 5);
    // The inline control and all four calls must produce the same interned
    // expression. The offset, caller's parameter and state are distinct.
    for branch in &branches[..4] {
        assert_eq!(branch.updates, branches[4].updates);
    }
}

#[test]
fn the_tlc_profile_is_refused() {
    let analysis = dive_api::dive_sema::analyze_source(
        "Lowered.tla",
        "---- MODULE Lowered ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0\n====\n",
        &dive_api::dive_sema::Options::default(),
    );
    let input = symbolic::export(&analysis, CFG, InputFormat::Safety, Profile::Tlc)
        .unwrap_or_else(|error| panic!("{}", error.message()));
    let refused = dive_symbolic::lower::lower(&input).map_err(|unsupported| unsupported.detail);
    assert!(
        refused.as_ref().is_err_and(|detail| detail.contains("TLC")),
        "{refused:?}"
    );
}

#[test]
fn every_domain_of_several_bounds_is_built() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E a \in {}, b \in x .. 1 : x' = a
Inv == \A a \in {}, b \in x .. 1 : a = b
====
",
        CFG,
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.actions[0].branches[0].faults.len(), 2);
    assert_eq!(system.invariants[0].faults.len(), 2);
}

#[test]
fn a_domain_that_cannot_be_enumerated_is_an_error_under_several_bounds() {
    let system = lower(
        r"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == \A a \in {}, b \in Nat : a = b
====
",
        CFG,
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    let fault = system.invariants[0].faults[1].when;
    assert_eq!(
        system.terms.get(fault),
        Some(&Term::Const(Datum::Bool(true)))
    );
}

#[test]
fn an_action_builds_the_domain_of_a_quantifier_with_no_members() {
    let system = lower(
        r#"---- MODULE Lowered ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == (\A v \in ({} \cap ({"a"} \ {x})) : TRUE) /\ x' = x
Inv == x = 1
====
"#,
        CFG,
    )
    .unwrap_or_else(|detail| panic!("{detail}"));
    assert_eq!(system.actions[0].branches[0].faults.len(), 1);
}

#[test]
fn lowering_never_drops_a_configured_property() {
    fn refusal(input: &dive_symbolic::SymbolicInput) -> Option<String> {
        dive_symbolic::lower::lower(input).err().map(|e| e.detail)
    }

    let analysis = dive_api::dive_sema::analyze_source(
        "Lowered.tla",
        r"---- MODULE Lowered ----
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == ~x
Fixed == [][x' = x]_x
====
",
        &dive_api::dive_sema::Options::default(),
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Fixed\n";
    let mut input = symbolic::export(&analysis, cfg, InputFormat::OrbitProof, Profile::Default)
        .unwrap_or_else(|error| panic!("{}", error.message()));
    assert_eq!(refusal(&input).as_deref(), Some("action property Fixed"));
    input.step_properties = Some(Vec::new());
    assert!(dive_symbolic::lower::lower(&input).is_ok());
    input.init_properties.clone_from(&input.invariants);
    assert_eq!(refusal(&input).as_deref(), Some("initial property Inv"));
}
