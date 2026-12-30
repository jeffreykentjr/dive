//! D-016: the default profile applies a `SYMMETRY` reduction only to a model
//! that is shown to stay the same under its permutations, so that a violation
//! is never hidden. Each asymmetric model has a symmetric twin that keeps the
//! reduction.
#![allow(clippy::expect_used, reason = "finite model controls")]

use dive_api::{BudgetSetting, CheckRequest, ExitConvention, checkpoint};
use serde_json::Value;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

/// A directory of its own, removed when dropped.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "dive-symmetry-default-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).expect("scratch directory");
        Self(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The module header, constants, variable and `Sym` every small model shares.
fn module(body: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, Sequences, TLC\n\
         CONSTANTS P, p1, p2\nVARIABLE s\nSym == Permutations(P)\n{body}\n====\n"
    )
}

const VALUES: &str = "CONSTANTS P = {p1, p2, p3} p1 = p1 p2 = p2\nCHECK_DEADLOCK FALSE\n";

fn run(files: &[(&str, &str)], cfg: &str, workers: usize, tlc: bool) -> Value {
    run_in(&Scratch::new(), files, cfg, workers, tlc)
}

fn run_in(dir: &Scratch, files: &[(&str, &str)], cfg: &str, workers: usize, tlc: bool) -> Value {
    for (name, text) in files {
        std::fs::write(dir.0.join(name), text).expect("module");
    }
    std::fs::write(dir.0.join("M.cfg"), cfg).expect("configuration");
    // When the test made the directory, the search stores its states there.
    let spill = Some(dir.0.join("spill")).filter(|d| d.exists());
    dive_api::check_file(&CheckRequest {
        predecessor_memory_bytes: spill.as_ref().map(|_| 0),
        predecessor_directory: spill,
        ..request(dir, workers, tlc)
    })
    .expect("check")
    .to_json_with_exit_convention(ExitConvention::Tlc)
}

fn request(dir: &Scratch, workers: usize, tlc: bool) -> CheckRequest {
    CheckRequest {
        file: dir.0.join("M.tla"),
        compat_tlc: tlc,
        seed: Some(0),
        fp: Some(0),
        workers: Some(workers),
        time_limit: BudgetSetting::Unlimited,
        max_memory: BudgetSetting::Unlimited,
        ..Default::default()
    }
}

fn distinct(report: &Value) -> u64 {
    report["statistics"]["distinct"].as_u64().expect("distinct")
}

/// The run with `SYMMETRY Sym` uses the reduction and keeps the verdict of
/// the run without it.
fn keeps(files: &[(&str, &str)], cfg: &str) {
    for workers in [1, 4] {
        let reduced = run(files, &format!("{cfg}SYMMETRY Sym\n"), workers, false);
        let full = run(files, cfg, workers, false);
        assert_eq!(reduced["symmetry_use"]["effective"], "reduced", "{reduced}");
        assert!(reduced["symmetry_use"]["reason"].is_null(), "{reduced}");
        assert_eq!(reduced["exit_code"], full["exit_code"], "{reduced}");
        assert_eq!(reduced["verdict"], "success", "{reduced}");
        assert!(distinct(&reduced) < distinct(&full), "{reduced}");
    }
}

/// The run with `SYMMETRY Sym` gives the result of the run without it, and
/// its reason holds `reason`.
fn loses(files: &[(&str, &str)], cfg: &str, exit: i64, reason: &str) {
    for workers in [1, 4] {
        let checked = run(files, &format!("{cfg}SYMMETRY Sym\n"), workers, false);
        let full = run(files, cfg, workers, false);
        let used = &checked["symmetry_use"];
        assert_eq!(used["effective"], "unreduced", "{checked}");
        assert_eq!(used["declared"], "Sym");
        let given = used["reason"].as_str().expect("reason");
        assert!(given.contains(reason), "{given}");
        assert!(
            checked["notes"].as_array().expect("notes").iter().any(|n| n
                .as_str()
                .is_some_and(|n| n.starts_with("SYMMETRY Sym is not applied: "))),
            "{checked}"
        );
        for field in ["exit_code", "verdict", "property", "statistics"] {
            assert_eq!(checked[field], full[field], "{field}: {checked}");
        }
        assert_eq!(
            checked["exit_code"], exit,
            "{checked}\nwithout SYMMETRY: {full}"
        );
    }
}

const GROW: &str = "Init == s = {}\nNext == \\E p \\in P \\ s : s' = s \\cup {p}\n";

#[test]
fn a_named_value_in_an_invariant_or_an_action_property_is_checked() {
    let text = module(&format!(
        "{GROW}Inv == s # {{p2}}\nStep == [][s = {{p2}} => s' = {{p2}}]_s\n\
         Type == s \\subseteq P\nGrows == [][\\A p \\in P : p \\in s => p \\in s']_s"
    ));
    let files = [("M.tla", text.as_str())];
    let base = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Type\n");
    loses(
        &files,
        &format!("{base}INVARIANT Inv\n"),
        12,
        "invariant Inv depends on p2",
    );
    loses(
        &files,
        &format!("{base}PROPERTY Step\n"),
        13,
        "property Step depends on p2",
    );
    keeps(&files, &format!("{base}PROPERTY Grows\n"));
    // `--compat=tlc` hides both violations, as TLC does.
    for check in ["INVARIANT Inv", "PROPERTY Step"] {
        let report = run(&files, &format!("{base}{check}\nSYMMETRY Sym\n"), 1, true);
        assert_eq!(report["exit_code"], 0, "{report}");
        assert_eq!(report["symmetry_use"]["effective"], "reduced");
    }
}

#[test]
fn an_asymmetric_init_or_next_is_searched_in_full() {
    let init = module(
        "Init == s = {p2}\nNext == \\E p \\in P \\ s : s' = s \\cup {p}\n\
         Inv == \\A p \\in P : Cardinality(s) < 4",
    );
    let next = module(
        "Init == s = {}\nNext == \\/ \\E p \\in P \\ s : s' = s \\cup {p}\n        \
         \\/ s = {p1} /\\ s' = P\nInv == Cardinality(s) < 4",
    );
    let cfg = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Inv\n");
    loses(&[("M.tla", &init)], &cfg, 0, "Init depends on p2");
    loses(&[("M.tla", &next)], &cfg, 0, "Next depends on p1");
    let twin = module(&format!("{GROW}Inv == Cardinality(s) < 4"));
    keeps(&[("M.tla", &twin)], &cfg);
}

#[test]
fn constraints_are_judged_as_the_roles_they_are() {
    let text = module(&format!(
        "{GROW}Inv == Cardinality(s) < 4\nBound == p1 \\notin s\nAct == p1 \\notin s'\n\
         Small == Cardinality(s) < 2"
    ));
    let files = [("M.tla", text.as_str())];
    let base = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Inv\n");
    loses(
        &files,
        &format!("{base}CONSTRAINT Bound\n"),
        0,
        "constraint Bound depends on p1",
    );
    loses(
        &files,
        &format!("{base}ACTION_CONSTRAINT Act\n"),
        0,
        "action constraint Act depends on p1",
    );
    keeps(&files, &format!("{base}CONSTRAINT Small\n"));
}

#[test]
fn a_choice_among_permuted_values_is_met_while_checking() {
    let cfg = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Inv\n");
    // The first of the elements in canonical order is p1, so {p2} is hidden.
    let first = module(&format!(
        "{GROW}Inv == s # {{}} => (CHOOSE p \\in P : TRUE) \\in s \\/ Cardinality(s) > 1"
    ));
    loses(
        &[("M.tla", &first)],
        &cfg,
        12,
        "a CHOOSE with several witnesses",
    );
    // One witness: the choice follows the permutation.
    let only = module(&format!(
        "{GROW}Inv == Cardinality(s) = 1 => (CHOOSE p \\in P : p \\in s) \\in s"
    ));
    keeps(&[("M.tla", &only)], &cfg);
    // Several witnesses that agree on the field read.
    let field = module(&format!(
        "{GROW}Recs == {{[who |-> p, size |-> Cardinality(s)] : p \\in P}}\n\
         Inv == (CHOOSE r \\in Recs : TRUE).size < 4"
    ));
    keeps(&[("M.tla", &field)], &cfg);
    let differs = module(&format!(
        "{GROW}Recs == {{[who |-> p, in |-> p \\in s] : p \\in P}}\n\
         Inv == Cardinality(s) = 1 => (CHOOSE r \\in Recs : TRUE).in"
    ));
    loses(
        &[("M.tla", &differs)],
        &cfg,
        12,
        "a CHOOSE with several witnesses",
    );
    // Numbers have one order whatever the permutation.
    let number = module(&format!(
        "{GROW}Inv == (CHOOSE n \\in 0..5 : n >= Cardinality(s)) < 4"
    ));
    keeps(&[("M.tla", &number)], &cfg);
}

#[test]
fn a_choice_inside_a_powerset_filter_is_met() {
    // The filter is enumerated through a rewrite that falls back to the
    // filter itself after an error.
    let cfg = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let text = module(&format!(
        "{GROW}Pick(S) == CHOOSE p \\in S : TRUE\n\
         Inv == \\A t \\in {{u \\in SUBSET P : \\A p \\in u : p # Pick(P \\cup s)}} : Cardinality(t) < 3"
    ));
    let report = run(
        &[("M.tla", &text)],
        &format!("{cfg}SYMMETRY Sym\n"),
        1,
        false,
    );
    let full = run(&[("M.tla", &text)], &cfg, 1, false);
    assert_eq!(report["exit_code"], full["exit_code"], "{report}");
    assert_eq!(report["symmetry_use"]["effective"], "unreduced", "{report}");
}

#[test]
fn a_constant_choice_counts_by_its_value() {
    let cfg = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let leader = module(&format!(
        "{GROW}Leader == CHOOSE p \\in P : TRUE\nInv == s = {{}} \\/ Leader \\in s \\/ Cardinality(s) > 1"
    ));
    loses(
        &[("M.tla", &leader)],
        &cfg,
        12,
        "invariant Inv depends on the value of Leader",
    );
    let quorum = module(&format!(
        "{GROW}Size == CHOOSE n \\in 0..3 : \\E Q \\in SUBSET P : Cardinality(Q) = n /\\ 2 * n > 3\n\
         Inv == Cardinality(s) <= Size + 1"
    ));
    keeps(&[("M.tla", &quorum)], &cfg);
    // Naming every permuted value names none of them.
    let all = module(&format!(
        "{GROW}Both == {{p1, p2}} \\cup P\nInv == s \\subseteq Both"
    ));
    keeps(&[("M.tla", &all)], &cfg);
}

#[test]
fn a_named_value_is_found_behind_a_definition_an_override_and_an_instance() {
    let init = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let definition = module(&format!(
        "{GROW}Special == p2\nIs(x) == x = Special\nInv == \\A p \\in s : ~(s = {{p}} /\\ Is(p))"
    ));
    loses(
        &[("M.tla", &definition)],
        &format!("{VALUES}{init}"),
        12,
        "invariant Inv depends on p2",
    );
    let twin = module(&format!(
        "{GROW}Special == P\nIs(x) == x \\in Special\nInv == \\A p \\in s : Is(p)"
    ));
    keeps(&[("M.tla", &twin)], &format!("{VALUES}{init}"));

    let named = module(&format!(
        "{GROW}Special == P\nOther == {{p2}}\nInv == s # Special"
    ));
    let base = format!("{VALUES}{init}CONSTANT Special <- Other\n");
    loses(
        &[("M.tla", &named)],
        &base,
        12,
        "invariant Inv depends on p2",
    );
    let whole = module(&format!(
        "{GROW}Special == {{}}\nOther == P\nInv == s \\subseteq Special"
    ));
    keeps(
        &[("M.tla", &whole)],
        &format!("{VALUES}{init}CONSTANT Special <- Other\n"),
    );

    let inner = "---- MODULE Inner ----\nCONSTANT C\nVARIABLE v\nGood == v # C\n====\n";
    let through = module(&format!(
        "{GROW}I == INSTANCE Inner WITH v <- s, C <- {{p2}}\nInv == I!Good"
    ));
    loses(
        &[("M.tla", &through), ("Inner.tla", inner)],
        &format!("{VALUES}{init}"),
        12,
        "invariant Inv depends on p2",
    );
    // Only the definitions a role uses count, also of an instance in a LET.
    let unused = "---- MODULE Inner ----\nCONSTANT C\nVARIABLE v\nNone == CHOOSE n : n \\notin C\n\
                  Good == v \\subseteq C\n====\n";
    let inside = module(&format!(
        "{GROW}Inv == LET I == INSTANCE Inner WITH v <- s, C <- P IN I!Good"
    ));
    keeps(
        &[("M.tla", &inside), ("Inner.tla", unused)],
        &format!("{VALUES}{init}"),
    );
    let kept = module(&format!(
        "{GROW}I == INSTANCE Inner WITH v <- s, C <- P \\cup {{4}}\nInv == I!Good"
    ));
    keeps(
        &[("M.tla", &kept), ("Inner.tla", inner)],
        &format!("{VALUES}{init}"),
    );
}

#[test]
fn two_permuted_sets_are_judged_together() {
    let text = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, TLC\nCONSTANTS P, Q, q2\nVARIABLES s, t\n\
             Sym == Permutations(P) \\cup Permutations(Q)\n\
             Init == s = {{}} /\\ t = {{}}\n\
             Next == \\/ \\E p \\in P \\ s : s' = s \\cup {{p}} /\\ UNCHANGED t\n        \
             \\/ \\E q \\in Q \\ t : t' = t \\cup {{q}} /\\ UNCHANGED s\n\
             Inv == {inv}\n====\n"
        )
    };
    let cfg = "CONSTANTS P = {p1, p2} Q = {q1, q2} q2 = q2\nCHECK_DEADLOCK FALSE\n\
               INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let named = text("s = {} \\/ t # {q2}");
    loses(&[("M.tla", &named)], cfg, 12, "invariant Inv depends on q2");
    let twin = text("Cardinality(s) + Cardinality(t) < 5");
    keeps(&[("M.tla", &twin)], cfg);
}

#[test]
fn library_operators_that_read_an_order_or_a_name_are_tested() {
    let cfg = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let printed = module(&format!(
        "{GROW}Inv == \\A p \\in s : ~(Cardinality(s) = 1 /\\ ToString(p) = \"p2\")"
    ));
    loses(&[("M.tla", &printed)], &cfg, 12, "TLC!ToString");
    let sized = module(&format!("{GROW}Inv == ToString(Cardinality(s)) # \"4\""));
    keeps(&[("M.tla", &sized)], &cfg);
}

#[test]
fn a_symmetry_that_permutes_nothing_reports_no_use() {
    let text = module(&format!("{GROW}Inv == s # {{p2}}"));
    let cfg = "CONSTANTS P = {p1} p1 = p1 p2 = p2\nCHECK_DEADLOCK FALSE\n\
               INIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\n";
    let report = run(&[("M.tla", &text)], cfg, 1, false);
    assert!(report["symmetry_use"].is_null(), "{report}");
    assert_eq!(report["exit_code"], 0, "{report}");
}

const CHECK: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn a_named_value_in_a_let_is_checked() {
    let cfg = format!("{VALUES}{CHECK}");
    // `@@` is `p2` in the model and `P` in its symmetric twin.
    for text in [
        "Inv == LET t == @@ IN s # {t}",
        "Inv == LET t == {@@} IN s # t",
        "Inv == LET t == @@ IN LET u == {t} IN s # u",
        "Inv == LET t == @@ u == {t} IN s # u",
        "Inv == \\A q \\in {0} : LET t == @@ IN s # {t}",
        "Inv == CASE s = {} -> TRUE [] OTHER -> LET t == {@@} IN s # t",
        "W(x) == s # {x}\nInv == LET t == @@ IN W(t)",
        "With(F(_), x) == F(x)\nInv == With(LAMBDA x : LET t == {@@} IN x # t, s)",
        "Two == LET t == @@ IN t\nInv == s # {Two}",
        "Two == @@\nInv == LET t == Two IN s # {t}",
        "Inv == LET t(x) == x = {@@} IN ~t(s)",
        "Inv == LET t == @@ u(x) == x = {t} IN ~u(s)",
        "Inv == LET t[n \\in 0..1] == IF n = 0 THEN {@@} ELSE t[0] IN s # t[1]",
    ] {
        let named = module(&format!("{GROW}{}", text.replace("@@", "p2")));
        loses(
            &[("M.tla", &named)],
            &cfg,
            12,
            "invariant Inv depends on p2",
        );
        let twin = module(&format!("{GROW}{}", text.replace("@@", "P")));
        keeps(&[("M.tla", &twin)], &cfg);
    }
    let next = |value: &str| {
        module(&format!(
            "Init == s = {{}}\nNext == LET t == {{{value}}} IN \\E p \\in P \\ s : \
             s' = (IF t = s THEN P ELSE s \\cup {{p}})\nInv == Cardinality(s) < 4"
        ))
    };
    loses(&[("M.tla", &next("p2"))], &cfg, 0, "Next depends on p2");
    keeps(&[("M.tla", &next("P"))], &cfg);
}

#[test]
fn a_choice_in_a_let_of_a_constant_definition_counts_by_its_value() {
    let cfg = format!("{VALUES}{CHECK}");
    for (definition, inv) in [
        (
            "First == LET t == CHOOSE p \\in P : TRUE IN t",
            "Cardinality(s) = 1 => First \\in s",
        ),
        (
            "Nm == LET t == [p \\in P |-> ToString(p)] IN t",
            "\\A p \\in s : Nm[p] = \"p2\" => Cardinality(s) > 1",
        ),
    ] {
        let text = module(&format!("{GROW}{definition}\nInv == {inv}"));
        loses(
            &[("M.tla", &text)],
            &cfg,
            12,
            "invariant Inv depends on the value of",
        );
    }
    let twin = module(&format!(
        "{GROW}First == LET t == CHOOSE Q \\in {{P}} : TRUE IN t\nInv == s \\subseteq First"
    ));
    keeps(&[("M.tla", &twin)], &cfg);
}

const SEVERAL: &str = "a CHOOSE with several witnesses";

/// Two of the three values are witnesses once one is in `s`; with
/// `Only`, one is.
const PICKS: &str = "Several == CHOOSE p \\in P : p \\notin s\n\
     Only == CHOOSE p \\in P : p \\in s\nOne == Cardinality(s) = 1\n\
     With(F(_), x) == F(x)\nId(x) == x\nType == s \\subseteq P\n";

#[test]
fn a_second_witness_is_sought_wherever_a_choice_is_evaluated() {
    let base = format!("{VALUES}INIT Init\nNEXT Next\nINVARIANT Type\n");
    let next = |guard: &str| {
        format!("Init == s = {{}}\nNext == \\E p \\in P \\ s : s' = s \\cup {{p}} /\\ {guard}\n")
    };
    // `@@` is `Several` in the model and `Only` in its twin.
    for (place, body, check) in [
        ("guard", next("(One => @@ \\in P)"), ""),
        (
            "effect",
            next("TRUE").replace("s \\cup {p}", "s \\cup (IF One THEN {p, @@} ELSE {p})"),
            "",
        ),
        (
            "ENABLED",
            format!("{GROW}En == One => ENABLED (s' = {{@@}})"),
            "INVARIANT En",
        ),
        (
            "constraint",
            format!("{GROW}Con == One => @@ \\in P"),
            "CONSTRAINT Con",
        ),
        (
            "action constraint",
            format!("{GROW}Act == One => @@ \\in P"),
            "ACTION_CONSTRAINT Act",
        ),
        (
            "invariant",
            format!("{GROW}Ok == One => @@ \\in P"),
            "INVARIANT Ok",
        ),
        (
            "property",
            format!("{GROW}Ok == [][One => @@ \\in P]_s"),
            "PROPERTY Ok",
        ),
        (
            "argument",
            format!("{GROW}Ok == One => With(Id, @@) \\in P"),
            "INVARIANT Ok",
        ),
        (
            "LET",
            format!("{GROW}Ok == One => LET t == @@ IN {{t}} \\subseteq P"),
            "INVARIANT Ok",
        ),
        (
            "lazy set",
            format!("{GROW}Ok == One => {{}} \\in {{t \\in SUBSET P : @@ \\notin t}}"),
            "INVARIANT Ok",
        ),
        (
            "function",
            format!("{GROW}Ok == One => [n \\in 0..1 |-> <<n, @@>>][1][2] \\in P"),
            "INVARIANT Ok",
        ),
        (
            "set map",
            format!("{GROW}Ok == One => {{<<n, @@>> : n \\in 0..1}} # {{}}"),
            "INVARIANT Ok",
        ),
        (
            "used twice",
            format!("{GROW}Ok == One => (@@ \\in P /\\ {{@@}} \\cap P = {{@@}})"),
            "INVARIANT Ok",
        ),
    ] {
        let cfg = format!("{base}{check}\n");
        let several = module(&format!("{PICKS}{}", body.replace("@@", "Several")));
        println!("{place}");
        loses(&[("M.tla", &several)], &cfg, 0, SEVERAL);
        let only = module(&format!("{PICKS}{}", body.replace("@@", "Only")));
        keeps(&[("M.tla", &only)], &cfg);
    }
    // A success under a `VIEW` is searched again without the `VIEW` (D-058),
    // so a choice in it has no part in the result and costs no reduction.
    for choice in ["Several", "Only"] {
        let view = module(&format!(
            "{PICKS}{GROW}Vw == <<s, IF One THEN {{{choice}}} ELSE {{}}>>"
        ));
        keeps(&[("M.tla", &view)], &format!("{base}VIEW Vw\n"));
    }
    // Level-constant choices that no definition names: the compiler folds
    // them, or keeps their first value for the run.
    for inv in [
        "One => (CHOOSE p \\in P : TRUE) \\in P",
        "One => Id(CHOOSE p \\in P : p \\in P) \\in P",
        "One => \\E n \\in 0..1 : n = 1 /\\ (CHOOSE Q \\in SUBSET P : Cardinality(Q) = 1) # {}",
    ] {
        let text = module(&format!("{PICKS}{GROW}Inv == {inv}"));
        loses(&[("M.tla", &text)], &format!("{VALUES}{CHECK}"), 0, SEVERAL);
    }
}

#[test]
fn a_choice_made_at_start_up_is_tested_again_in_the_search() {
    // Start-up evaluates `Size` without the test: its value stays the same
    // whatever `Pick(P)` is. The invariant uses the same call.
    let text = |inv: &str| {
        module(&format!(
            "{GROW}Pick(S) == CHOOSE p \\in S : TRUE\nSize == Cardinality({{Pick(P)}})\n\
             Inv == Size = 1 /\\ (Cardinality(s) = 1 => {inv})"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}");
    loses(&[("M.tla", &text("Pick(P) \\in s"))], &cfg, 12, SEVERAL);
    keeps(&[("M.tla", &text("Pick(s) \\in s"))], &cfg);
}

#[test]
fn a_choice_first_met_deep_in_the_search_is_tested() {
    // One state in a chain of 60 has two witnesses, so one worker meets it.
    let text = |choice: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, TLC\nCONSTANTS P, p1, p2\n\
             VARIABLES s, n\nSym == Permutations(P)\n\
             Init == s \\in {{{{p}} : p \\in P}} /\\ n = 0\n\
             Next == n < 60 /\\ n' = n + 1 /\\ UNCHANGED s\n\
             Inv == n = 57 => (CHOOSE p \\in P : {choice}) \\in s\n====\n"
        )
    };
    let cfg = format!("{VALUES}{CHECK}");
    loses(&[("M.tla", &text("p \\in P"))], &cfg, 12, SEVERAL);
    keeps(&[("M.tla", &text("p \\in s"))], &cfg);
}

#[test]
fn a_failure_while_looking_for_a_second_witness_is_not_an_error_of_the_model() {
    // The choice takes the permuted value; the number after it fails.
    let body = |last: &str| {
        module(&format!(
            "{GROW}Inv == Cardinality(s) = 1 => \
             (CHOOSE x \\in P \\cup {{1}} : IF x \\in P THEN x \\in s ELSE {last}) \\in s"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}");
    let fails = "a CHOOSE that fails for some element";
    loses(&[("M.tla", &body("Head(<<>>) = 1"))], &cfg, 0, fails);
    loses(&[("M.tla", &body("Assert(FALSE, \"no\")"))], &cfg, 0, fails);
    keeps(&[("M.tla", &body("FALSE"))], &cfg);
    // The field of a later witness fails.
    let field = module(&format!(
        "{GROW}Inv == Cardinality(s) = 1 => \
         (CHOOSE r \\in {{[n |-> p, a |-> 1] : p \\in P}} \\cup {{[z |-> 1, y |-> 1, x |-> 1]}} : TRUE).a = 1"
    ));
    loses(&[("M.tla", &field)], &cfg, 0, fails);
}

#[test]
fn a_field_must_agree_for_every_witness() {
    // In canonical order the witness that differs is the last of three.
    let text = |field: &str| {
        module(&format!(
            "{GROW}Recs == {{[a |-> IF p \\in s THEN 1 ELSE 0, who |-> p] : p \\in P}}\n\
             Inv == Cardinality(s) = 1 => (CHOOSE r \\in Recs : TRUE).a {field}"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}");
    loses(&[("M.tla", &text("= 0"))], &cfg, 0, SEVERAL);
    let agree = text("= 0").replace("THEN 1", "THEN 0");
    keeps(&[("M.tla", &agree)], &cfg);
}

#[test]
fn nothing_of_the_first_search_is_left_after_the_second() {
    let text = module(
        "Init == s = {} /\\ PrintT(\"start\")\n\
         Next == \\E p \\in P \\ s : s' = s \\cup {p} /\\ PrintT(Cardinality(s))\n\
         Inv == Cardinality(s) = 2 => (CHOOSE p \\in P : TRUE) \\in P",
    );
    let files = [("M.tla", text.as_str())];
    let cfg = format!("{VALUES}{CHECK}");
    let dir = Scratch::new();
    std::fs::create_dir(dir.0.join("spill")).expect("spill directory");
    let checked = run_in(&dir, &files, &format!("{cfg}SYMMETRY Sym\n"), 1, false);
    let full = run(&files, &cfg, 1, false);
    assert_eq!(
        checked["symmetry_use"]["effective"], "unreduced",
        "{checked}"
    );
    for field in ["exit_code", "verdict", "statistics", "output", "warnings"] {
        assert_eq!(checked[field], full[field], "{field}: {checked}");
    }
    let printed = full["output"].as_array().expect("output");
    assert!(printed.len() > 8, "{full}");
    let told = checked["notes"].as_array().expect("notes").iter();
    assert_eq!(
        told.filter(|n| n.to_string().contains("SYMMETRY")).count(),
        1,
        "{checked}"
    );
    assert_eq!(
        checked["predecessor_storage"]["committed_records"],
        distinct(&full),
        "{checked}"
    );
    let left = std::fs::read_dir(dir.0.join("spill")).expect("spill directory");
    assert_eq!(left.count(), 0);
}

#[test]
fn a_violation_found_with_the_reduction_replays() {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    // The violation and a choice with several witnesses are met in the same
    // level, in either order.
    for inv in [
        "Cardinality(s) < 2",
        "Cardinality(s) < 2 /\\ (CHOOSE p \\in P : p \\notin s) \\in P",
        "(CHOOSE p \\in P : p \\notin s) \\in P /\\ Cardinality(s) < 1",
        "Cardinality(s) = 2 => (CHOOSE p \\in P : p \\in s) \\notin s",
    ] {
        let text = module(&format!("{GROW}Inv == {inv}"));
        for workers in [1, 4] {
            let dir = Scratch::new();
            let cfg = format!("{VALUES}{CHECK}SYMMETRY Sym\n");
            let report = run_in(&dir, &[("M.tla", &text)], &cfg, workers, false);
            assert_eq!(report["exit_code"], 12, "{report}");
            let trace = TraceDoc::from_json(&report).expect("trace");
            // The trace is one of the model without `SYMMETRY`.
            std::fs::write(dir.0.join("M.cfg"), format!("{VALUES}{CHECK}")).expect("cfg");
            let model = SpecModel::load(
                &dir.0.join("M.tla"),
                &dir.0.join("M.cfg"),
                &TraceOptions {
                    run: Some((0, 0)),
                    ..TraceOptions::default()
                },
            )
            .expect("model");
            assert_eq!(
                model.try_validate(&trace).expect("replay").validation,
                Validation::Valid,
                "{inv}"
            );
        }
    }
}

#[test]
fn a_declared_set_that_is_not_a_group_is_judged_by_what_it_generates() {
    let text = |sym: &str, inv: &str| {
        module(&format!(
            "Ring == [p \\in P |-> IF p = p1 THEN p2 ELSE IF p = p2 THEN p3 ELSE p1]\n\
             {GROW}Inv == {inv}"
        ))
        .replace(
            "Sym == Permutations(P)",
            &format!("p3 == CHOOSE p \\in P : p \\notin {{p1, p2}}\nMoves == {sym}\nSym == Moves"),
        )
    };
    let cfg = format!("{VALUES}{CHECK}");
    // The turn back is not in the set. A set of one permutation is refused,
    // so it holds the one that moves nothing as well. `Sym` names it by a
    // definition: a set written out in `Sym` itself is ignored with a
    // warning, as in TLC.
    let turn = "{(p1 :> p2) @@ (p2 :> p3) @@ (p3 :> p1), [p \\in P |-> p]}";
    let swaps = "{(p1 :> p2) @@ (p2 :> p1) @@ (p3 :> p3), (p2 :> p3) @@ (p3 :> p2) @@ (p1 :> p1)}";
    let ring = "\\A p \\in s : Ring[p] # p";
    let size = "Cardinality(s) < 4";
    // A ring stays the same when it is turned, but no swap keeps it.
    keeps(&[("M.tla", &text(turn, ring))], &cfg);
    loses(&[("M.tla", &text(swaps, ring))], &cfg, 0, "p1");
    keeps(&[("M.tla", &text(swaps, size))], &cfg);
    for sym in [turn, swaps] {
        // No single swap moves p1 to p3; two together do.
        loses(&[("M.tla", &text(sym, "s # {p3}"))], &cfg, 12, "p2");
        loses(&[("M.tla", &text(sym, "s # {p1}"))], &cfg, 12, "p1");
    }
}

#[test]
fn an_error_that_the_reduction_hides_stands_in_front_of_no_violation() {
    // `One` fails for `{p2}` and holds for `{p1}`, the state that stands for
    // both. The reduction hides that where the formula has one value. The
    // search then goes on and finds the violation at three elements. Where
    // every element or every successor is tried, it meets the error too.
    let one = "One(t) == Cardinality(t) = 1 => \\E p \\in P : IF p \\in t THEN TRUE ELSE Head(<<>>) = 1\n";
    let grow = "Init == s = {}\n";
    let next = |guard: &str| {
        format!(
            "{grow}Next == \\E p \\in P \\ s : {guard}s' = s \\cup {{p}}\nInv == Cardinality(s) < 3"
        )
    };
    let plain = next("");
    let check = CHECK.to_owned();
    let mut found = Vec::new();
    for (place, body, cfg) in [
        ("guard", next("One(s) /\\ "), check.clone()),
        ("later guard", next("One(s') /\\ "), check.clone()),
        (
            "ENABLED",
            next("ENABLED (One(s) /\\ s' = s) /\\ "),
            check.clone(),
        ),
        (
            "chosen value",
            next("s \\in {t \\in SUBSET P : One(s)} /\\ "),
            check.clone(),
        ),
        (
            "constraint",
            format!("{plain}\nCon == One(s)"),
            format!("{check}CONSTRAINT Con\n"),
        ),
        (
            "action constraint",
            format!("{plain}\nAct == One(s')"),
            format!("{check}ACTION_CONSTRAINT Act\n"),
        ),
        (
            "invariant",
            format!("{plain}\nTwo == One(s)"),
            format!("{check}INVARIANT Two\n"),
        ),
        (
            "property",
            format!("{plain}\nStep == [][One(s')]_s"),
            format!("{check}PROPERTY Step\n"),
        ),
    ] {
        let text = module(&format!("{one}{body}"));
        let files = [("M.tla", text.as_str())];
        let cfg = format!("{VALUES}{cfg}");
        let full = run(&files, &cfg, 1, false);
        let reduced = run(&files, &format!("{cfg}SYMMETRY Sym\n"), 1, false);
        assert_eq!(reduced["symmetry_use"]["effective"], "reduced", "{reduced}");
        // Several workers may keep another state, which fails.
        let many = run(&files, &format!("{cfg}SYMMETRY Sym\n"), 4, false);
        assert_ne!(many["verdict"], "success", "{many}");
        found.push(format!(
            "{place}: {} without, {} {} with",
            full["verdict"], reduced["verdict"], reduced["property"]
        ));
    }
    let error = "\"evaluation-error\"";
    let met = |place: &str| format!("{place}: {error} without, {error} null with");
    let hidden =
        |place: &str| format!("{place}: {error} without, \"invariant-violation\" \"Inv\" with");
    assert_eq!(
        found,
        [
            met("guard"),
            met("later guard"),
            hidden("ENABLED"),
            hidden("chosen value"),
            met("constraint"),
            met("action constraint"),
            hidden("invariant"),
            met("property"),
        ]
    );
}

#[test]
fn a_test_that_something_discards_still_ends_the_reduction() {
    // An equality that TLA+ leaves open decides between the branches, so the
    // refusal of the choice in one of them does not end the evaluation.
    let text = |choice: &str| {
        module(&format!(
            "{GROW}Inv == (IF Cardinality(s) = TRUE THEN {choice} ELSE TRUE)\n       \
             \\/ s \\in SUBSET P"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}");
    let discarded = "an expression whose value was discarded";
    loses(
        &[("M.tla", &text("(CHOOSE p \\in P : TRUE) \\in s"))],
        &cfg,
        0,
        discarded,
    );
    keeps(&[("M.tla", &text("(CHOOSE Q \\in {P} : TRUE) = s"))], &cfg);
}

/// A chain of `last` steps for each `{p}`. `inv` is the invariant.
fn chain(last: u32, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, TLC\nCONSTANTS P, p1, p2\n\
         VARIABLES s, n\nSym == Permutations(P)\n\
         Init == s \\in {{{{p}} : p \\in P}} /\\ n = 0\n\
         Next == n < {last} /\\ n' = n + 1 /\\ UNCHANGED s\nInv == {inv}\n====\n"
    )
}

/// An invariant whose first part, at `n = 0`, discards the refusal of a
/// choice among the permuted values.
const DISCARDS: &str = "(n = 0 => ((IF Cardinality(s) = TRUE THEN (CHOOSE p \\in P : TRUE) \\in s \
     ELSE TRUE) \\/ s \\in SUBSET P))";

/// The run of `text` with `SYMMETRY Sym` and a new store after every level.
fn compacted(text: &str, workers: usize) -> Value {
    let dir = Scratch::new();
    std::fs::write(dir.0.join("M.tla"), text).expect("module");
    std::fs::write(
        dir.0.join("M.cfg"),
        format!("{VALUES}{CHECK}SYMMETRY Sym\n"),
    )
    .expect("configuration");
    let report = dive_api::check_file(&CheckRequest {
        store_compact_bytes: Some(0),
        ..request(&dir, workers, false)
    })
    .expect("check")
    .to_json_with_exit_convention(ExitConvention::Tlc);
    let collections = &report["core"]["metrics"]["store_reclamation"]["collections"];
    assert!(collections.as_u64().is_some_and(|n| n > 0), "{report}");
    report
}

#[test]
fn a_store_built_during_the_search_still_tests_the_choices() {
    for workers in [1, 4] {
        for last in [1, 3] {
            let first = chain(
                last,
                &format!("n = {last} => s = {{CHOOSE p \\in P : TRUE}}"),
            );
            let report = compacted(&first, workers);
            assert_eq!(report["exit_code"], 12, "{report}");
            assert_eq!(report["symmetry_use"]["effective"], "unreduced", "{report}");
            assert_eq!(report["counterexample"]["validation"], "valid", "{report}");
            let own = chain(
                last,
                &format!("n = {last} => s = {{CHOOSE p \\in s : TRUE}}"),
            );
            let report = compacted(&own, workers);
            assert_eq!(report["exit_code"], 0, "{report}");
            assert_eq!(report["symmetry_use"]["effective"], "reduced", "{report}");
        }
        // The store that met the choice is gone when the search ends.
        let report = compacted(&chain(3, DISCARDS), workers);
        assert_eq!(report["exit_code"], 0, "{report}");
        let reason = report["symmetry_use"]["reason"].as_str().expect("reason");
        assert!(reason.contains("whose value was discarded"), "{report}");
    }
}

/// Saves the search of `text` after `levels` levels, then recovers it with
/// and without a new store after every level. Gives the report of the first
/// run and those of the recovered ones; none when nothing was saved.
fn recovered(text: &str, levels: u64, workers: usize) -> (Value, Vec<Value>) {
    let dir = Scratch::new();
    std::fs::write(dir.0.join("M.tla"), text).expect("module");
    std::fs::write(
        dir.0.join("M.cfg"),
        format!("{VALUES}{CHECK}SYMMETRY Sym\n"),
    )
    .expect("configuration");
    let mut saved = checkpoint::Request {
        path: dir.0.join("saved"),
        action: checkpoint::Action::PauseAfterLevels(levels),
        counters: checkpoint::Counters::Retain,
        config_source_sha256: None,
    };
    let mut check = request(&dir, workers, false);
    let first = dive_api::check_file_checkpoint(&check, &saved)
        .expect("pause")
        .to_json();
    if !saved.path.exists() {
        return (first, Vec::new());
    }
    assert_eq!(
        first["checkpoint"]["status"], "paused-incomplete",
        "{first}"
    );
    saved.action = checkpoint::Action::Recover;
    let mut rest = Vec::new();
    for compact in [None, Some(0)] {
        check.store_compact_bytes = compact;
        let report = dive_api::check_file_checkpoint(&check, &saved)
            .expect("recover")
            .to_json();
        rest.push(report);
    }
    (first, rest)
}

#[test]
fn a_recovered_search_still_tests_the_choices() {
    let refused = |report: &Value, what: &str| {
        assert_eq!(report["verdict"], "unsupported", "{report}");
        let said = report.to_string();
        assert!(said.contains(dive_core::PERMUTED_ORDER), "{report}");
        assert!(said.contains(what), "{report}");
        assert!(
            said.contains("Remove SYMMETRY from the configuration, or run without --checkpoint"),
            "{report}"
        );
    };
    for workers in [1, 4] {
        for levels in [0, 1, 2] {
            println!("{workers} workers, saved after {levels} levels");
            let (_, rest) = recovered(
                &chain(3, "n = 3 => s = {CHOOSE p \\in P : TRUE}"),
                levels,
                workers,
            );
            assert_eq!(rest.len(), 2);
            for report in &rest {
                refused(report, SEVERAL);
            }
            let (_, rest) = recovered(
                &chain(3, "n = 3 => s = {CHOOSE p \\in s : TRUE}"),
                levels,
                workers,
            );
            assert_eq!(rest.len(), 2);
            for report in &rest {
                assert_eq!(report["verdict"], "success", "{report}");
                assert_eq!(report["symmetry_use"]["effective"], "reduced", "{report}");
            }
            // A violation that every permutation keeps is found as before.
            let (_, rest) = recovered(&chain(3, "n < 3"), levels, workers);
            assert_eq!(rest.len(), 2);
            for report in &rest {
                assert_eq!(report["verdict"], "invariant-violation", "{report}");
                assert_eq!(report["counterexample"]["validation"], "valid", "{report}");
            }
            // An archive does not say that a choice was met and discarded.
            let (first, rest) = recovered(&chain(3, DISCARDS), levels, workers);
            assert!(rest.is_empty(), "{first}");
            refused(&first, "whose value was discarded");
        }
    }
    // One that is met after the restart counts too.
    let late = DISCARDS.replace("n = 0", "n = 3");
    let (_, rest) = recovered(&chain(3, &late), 1, 1);
    assert_eq!(rest.len(), 2);
    for report in &rest {
        refused(report, "whose value was discarded");
    }
}

#[test]
fn a_view_that_fails_in_a_state_left_out_is_not_passed_over() {
    // The `VIEW` has a value for `p1`, the state that stands for all three.
    let text = |last: &str| {
        module(&format!(
            "Init == s = 0\nNext == s = 0 /\\ s' \\in P\nInv == TRUE\n\
             Vw == <<s, s = 0 \\/ \\E p \\in P : IF p = s THEN TRUE ELSE {last}>>"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}VIEW Vw\n");
    loses(
        &[("M.tla", &text("Head(<<>>) = 1"))],
        &cfg,
        255,
        "a VIEW that fails in some permuted state",
    );
    keeps(&[("M.tla", &text("FALSE"))], &cfg);
    // Here it fails only behind `s = p2` and `s = p3`, which are met but not
    // searched, so no search with the reduction reaches such a state.
    let behind = |last: &str| {
        text(last)
            .replace("VARIABLE s\n", "VARIABLES s, t\n")
            .replace("Init == s = 0", "Init == s = 0 /\\ t = 0")
            .replace(
                "Next == s = 0 /\\ s' \\in P",
                "Next == \\/ s = 0 /\\ s' \\in P /\\ t' = t\n        \
                 \\/ s # 0 /\\ t = 0 /\\ t' \\in P \\ {s} /\\ s' = s",
            )
            .replace("<<s, s = 0", "<<s, t, t = 0")
    };
    loses(
        &[("M.tla", &behind("Head(<<>>) = 1"))],
        &cfg,
        255,
        "a VIEW that fails in some permuted state",
    );
    keeps(&[("M.tla", &behind("FALSE"))], &cfg);
}
