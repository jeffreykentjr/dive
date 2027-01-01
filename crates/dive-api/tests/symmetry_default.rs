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
fn an_error_that_only_a_removed_state_has_is_reported_everywhere() {
    // `One` fails for `{p2}` and holds for `{p1}`, the state that stands for
    // both.
    let one = "One(t) == Cardinality(t) = 1 => \\E p \\in P : IF p \\in t THEN TRUE ELSE Head(<<>>) = 1\n";
    let grow = "Init == s = {}\n";
    let next = |guard: &str| {
        format!(
            "{grow}Next == \\E p \\in P \\ s : {guard}s' = s \\cup {{p}}\nInv == Cardinality(s) < 3"
        )
    };
    let plain = next("");
    let check = CHECK.to_owned();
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
        for workers in [1, 4] {
            let full = run(&files, &cfg, workers, false);
            assert_eq!(full["verdict"], "evaluation-error", "{place}: {full}");
            let checked = run(&files, &format!("{cfg}SYMMETRY Sym\n"), workers, false);
            assert_eq!(checked["verdict"], full["verdict"], "{place}: {checked}");
            assert_eq!(
                checked["exit_code"], full["exit_code"],
                "{place}: {checked}"
            );
        }
    }
}

/// The reason of a run that found an error behind an early stop.
const BEHIND: &str = "an expression that fails for some element";

/// The run with `SYMMETRY Sym` drops the reduction and stops with the error of
/// the run without it.
fn fails(files: &[(&str, &str)], cfg: &str, reason: &str) {
    for workers in [1, 4] {
        let full = run(files, cfg, workers, false);
        assert_ne!(full["exit_code"], 0, "{full}");
        let checked = run(files, &format!("{cfg}SYMMETRY Sym\n"), workers, false);
        let used = &checked["symmetry_use"];
        assert_eq!(used["effective"], "unreduced", "{checked}");
        let given = used["reason"].as_str().expect("reason");
        assert!(given.contains(reason), "{given}");
        assert_eq!(checked["exit_code"], full["exit_code"], "{checked}");
        assert_eq!(checked["message"], full["message"], "{checked}");
    }
}

#[test]
fn an_early_stop_over_permuted_values_tries_the_elements_it_skips() {
    // At `s = {p1}` the first element decides and a later one fails; at
    // `s = {p2}` the one that fails comes first. Each twin has a value there.
    let cfg = format!("{VALUES}CONSTANT a = A_x\n{CHECK}");
    let text = |inv: &str| {
        module(&format!(
            "{GROW}Inv == Cardinality(s) = 1 => ({inv}) \\in BOOLEAN"
        ))
        .replace("TLC\n", "TLC, Functions, FiniteSetsExt, SequencesExt\n")
        .replace("P, p1, p2", "P, p1, p2, a")
    };
    let none = "1 \\div 0 = 1";
    for (inv, bad, good) in [
        ("\\E p \\in P : IF p \\in s THEN TRUE ELSE @", none, "FALSE"),
        ("\\A p \\in P : IF p \\in s THEN FALSE ELSE @", none, "TRUE"),
        (
            "\\E p, q \\in P : IF p \\in s THEN TRUE ELSE @",
            none,
            "FALSE",
        ),
        (
            "\\E <<p, q>> \\in P \\X P : IF p \\in s THEN TRUE ELSE @",
            none,
            "FALSE",
        ),
        (
            "\\E S \\in SUBSET P : S # {} /\\ IF S \\cap s # {} THEN TRUE ELSE @",
            none,
            "FALSE",
        ),
        (
            "[p \\in P |-> IF p \\in s THEN {-1} ELSE @] \\in [P -> SUBSET Nat]",
            "Nat",
            "{1}",
        ),
        (
            "{<<p, IF p \\in s THEN 3 ELSE @>> : p \\in P} \\in SUBSET (P \\X {1})",
            "a",
            "1",
        ),
        (
            "{<<p, IF p \\in s THEN 3 ELSE @>> : p \\in P} \\subseteq (P \\X {1})",
            "a",
            "1",
        ),
        (
            "[p \\in P |-> IF p \\in s THEN 1 ELSE @] = [p \\in P |-> 2]",
            "a",
            "2",
        ),
        (
            "{<<p, IF p \\in s THEN 1 ELSE @>> : p \\in P} = {<<p, 2>> : p \\in P}",
            "a",
            "2",
        ),
        (
            "FoldSet(LAMBDA p, held : held \\/ (IF p \\in s THEN TRUE ELSE @), FALSE, P)",
            none,
            "FALSE",
        ),
        (
            "FoldFunctionOnSet(LAMBDA v, held : held /\\ v + 1 = 3, TRUE, \
             [p \\in P |-> IF p \\in s THEN 1 ELSE @], P)",
            "TRUE",
            "2",
        ),
        (
            "ENABLED (\\E p \\in P : (IF p \\in s THEN TRUE ELSE @) /\\ s' = s)",
            none,
            "FALSE",
        ),
        (
            "ENABLED (s' \\in {t \\in SUBSET P : t # {} /\\ IF t \\cap s # {} THEN TRUE ELSE @})",
            none,
            "FALSE",
        ),
        (
            "ENABLED ((\\A p \\in P : IF p \\in s THEN FALSE ELSE @) /\\ s' = s)",
            none,
            "TRUE",
        ),
    ] {
        fails(&[("M.tla", &text(&inv.replace('@', bad)))], &cfg, BEHIND);
        keeps(&[("M.tla", &text(&inv.replace('@', good)))], &cfg);
    }
}

#[test]
fn library_calls_and_lazy_sets_try_the_elements_they_skip() {
    // As above, with two elements in `s` where a pair of them decides.
    let cfg = format!("{VALUES}CONSTANT a = A_x\n{CHECK}");
    let text = |size: usize, inv: &str| {
        module(&format!(
            "{GROW}Inv == Cardinality(s) = {size} => ({inv}) \\in BOOLEAN"
        ))
        .replace("TLC\n", "TLC, Functions, SequencesExt, BagsExt\n")
        .replace("P, p1, p2", "P, p1, p2, a")
    };
    for (size, inv, bad, good) in [
        (
            2,
            "IsInjective([p \\in P |-> IF p \\in s THEN 1 ELSE @])",
            "a",
            "2",
        ),
        (
            2,
            "LongestCommonPrefix({<<p, 1, 0>> : p \\in P} \\cup {<<p, @, 1>> : p \\in P \\ s}) = <<>>",
            "TRUE",
            "2",
        ),
        (
            1,
            "[d \\in P \\X {1} |-> 1] \\sqsubseteq \
             [d \\in {<<p, IF p \\in s THEN 2 ELSE @>> : p \\in P} |-> 1]",
            "a",
            "1",
        ),
        (
            1,
            "FoldFunction(LAMBDA v, held : held /\\ v + 1 = 3, TRUE, \
             [p \\in P |-> IF p \\in s THEN 1 ELSE @])",
            "TRUE",
            "2",
        ),
        (
            1,
            "FoldBag(LAMBDA held, d : held /\\ d[2] + 1 = 3, TRUE, \
             [d \\in {<<p, IF p \\in s THEN 1 ELSE @>> : p \\in P} |-> 1])",
            "TRUE",
            "2",
        ),
        (
            1,
            "[d \\in P \\X {1} |-> IF d[1] \\in s THEN 3 ELSE @] \\in [P \\X {1} -> {1}]",
            "a",
            "1",
        ),
        (
            1,
            "[p \\in P |-> IF p \\in s THEN p ELSE @] \\in [P -> {x \\in {1, TRUE} : x = 1}]",
            "a",
            "1",
        ),
        (
            1,
            "\\E f \\in [1..3 -> 0..400], p \\in P : IF p \\in s THEN f[1] = 0 ELSE @",
            "1 \\div 0 = 1",
            "TRUE",
        ),
        (
            1,
            "{[q \\in P |-> IF q = p THEN 1 ELSE 0] : p \\in P} \\in \
             SUBSET {f \\in [P -> 0..400] : \\A q \\in P : f[q] = 1 => IF q \\in s THEN @ ELSE FALSE}",
            "1 \\div 0 = 1",
            "TRUE",
        ),
    ] {
        fails(
            &[("M.tla", &text(size, &inv.replace('@', bad)))],
            &cfg,
            BEHIND,
        );
        keeps(&[("M.tla", &text(size, &inv.replace('@', good)))], &cfg);
    }
}

#[test]
fn a_powerset_restricted_by_its_guard_tries_the_subsets_it_skips() {
    // Only the subsets that satisfy the first conjunct are enumerated.
    let text = |last: &str| {
        module(&format!(
            "Init == s = {{[n |-> p, k |-> 1, up |-> FALSE] : p \\in P}}\n\
             Next == \\E r \\in s : ~r.up /\\ s' = (s \\ {{r}}) \\cup {{[r EXCEPT !.up = TRUE]}}\n\
             Inv == Cardinality({{r \\in s : r.up}}) = 1 =>\n  \
             (\\E S \\in SUBSET s : /\\ \\A e \\in S : e.k = 1\n                       \
                                  /\\ S # {{}}\n                       \
                                  /\\ IF \\E e \\in S : e.up THEN TRUE ELSE {last}) \\in BOOLEAN"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}");
    fails(&[("M.tla", &text("1 \\div 0 = 1"))], &cfg, BEHIND);
    keeps(&[("M.tla", &text("FALSE"))], &cfg);
}

#[test]
fn a_refusal_that_became_another_error_ends_the_reduction() {
    // Whether a set or a tuple is the number 1 is open. dive tries both
    // answers, and the refusal in one of them leaves the whole undecided, as
    // the search without the reduction does too.
    let text = module(&format!(
        "{GROW}Inv == Cardinality(s) = 1 => (ENABLED (\\E p \\in P : \
         FoldFunctionOnSet(LAMBDA v, held : held /\\ v = 1, TRUE, \
         [q \\in P |-> IF q \\in s THEN {{2}} ELSE <<1>>], P) /\\ s' = s)) \\in BOOLEAN"
    ))
    .replace("TLC\n", "TLC, Functions\n");
    let cfg = format!("{VALUES}{CHECK}");
    let discarded = "an expression whose value was discarded";
    loses(&[("M.tla", &text)], &cfg, 3, discarded);
}

#[test]
fn an_early_stop_over_values_that_no_permutation_moves_keeps_the_reduction() {
    // The error behind it is behind it in every state, as in TLC.
    let cfg = format!("{VALUES}{CHECK}");
    let text = |inv: &str| module(&format!("{GROW}Inv == Cardinality(s) = 1 => {inv}"));
    for inv in [
        "\\E n \\in 0..2 : n = 0 \\/ 1 \\div (n - 1) = 1",
        "(\\E p \\in P : p \\in s) \\/ 1 \\div 0 = 1",
        "<<0, Nat>> \\notin {1} \\X SUBSET Nat",
    ] {
        keeps(&[("M.tla", &text(inv))], &cfg);
    }
}

#[test]
fn elements_after_an_early_stop_leave_no_output() {
    // The reduction stays, and the skipped elements print nothing.
    let text = module(&format!(
        "{GROW}Inv == Cardinality(s) = 1 => \\E p \\in P : PrintT(<<\"tried\", p>>)"
    ));
    let files = [("M.tla", text.as_str())];
    let cfg = format!("{VALUES}{CHECK}");
    keeps(&files, &cfg);
    let reduced = run(&files, &format!("{cfg}SYMMETRY Sym\n"), 1, false);
    let printed = reduced.to_string().matches("tried").count();
    let source = 1;
    assert!(printed <= source, "{reduced}");
}

#[test]
fn a_question_that_a_part_of_a_huge_set_answers_ends_the_reduction() {
    // More functions than can be tried in each state follow the first one.
    let text = |over: &str| {
        module(&format!(
            "{GROW}Inv == Cardinality(s) = 1 => \\E f \\in [{over} -> 0..400] : s # {{}} /\\ \\A x \\in {over} : f[x] = 0"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}");
    let part = "part of a set too large to list";
    loses(&[("M.tla", &text("P"))], &cfg, 0, part);
    keeps(&[("M.tla", &text("1..3"))], &cfg);
}

/// `test`, asked in every state with one element.
fn at_one(test: &str) -> String {
    module(&format!("{GROW}Inv == Cardinality(s) = 1 => ({test})"))
}

#[test]
fn an_enabled_tries_only_the_choices_that_a_permutation_moves() {
    let cfg = format!("{VALUES}{CHECK}");
    for huge in ["[1..40 -> 0..1]", "SUBSET (1..22)", "1..2000000000"] {
        for test in [
            format!("ENABLED (s' \\in {huge})"),
            format!("ENABLED (\\E x \\in {huge} : s' = x)"),
            format!("ENABLED (s' \\in {{x \\in {huge} : x # 0}})"),
            // Each of the few choices that move has its own first successor.
            format!("ENABLED (\\E p \\in P : p \\notin s /\\ s' \\in {huge})"),
        ] {
            keeps(&[("M.tla", &at_one(&test))], &cfg);
        }
    }
    // The order of a disjunction stays.
    keeps(
        &[("M.tla", &at_one("ENABLED (s' = s \\/ s' = 1 \\div 0)"))],
        &cfg,
    );
    let fails_behind = "ENABLED (\\E p \\in P : s' = IF p \\in s THEN 1 ELSE 1 \\div 0)";
    fails(&[("M.tla", &at_one(fails_behind))], &cfg, BEHIND);
}

#[test]
fn more_choices_than_can_be_tried_end_the_reduction() {
    let cfg = format!("{VALUES}{CHECK}");
    let part = "part of a set too large to list";
    for test in [
        "ENABLED (s' \\in [P -> 0..400])",
        "ENABLED (\\E f \\in [P -> 0..400] : s' = f)",
        "ENABLED (s' \\in {f \\in [P -> 0..400] : s # {}})",
        // Few at each level, and many together.
        "ENABLED (\\E a, b, c, d, e, f \\in P : \\E g, h, i, j, k, l \\in P : s' = <<a, l>>)",
        "\\E a, b, c, d, e, f \\in P : \\E g, h, i, j, k, l \\in P : s # {}",
        "\\E p \\in P, n \\in 1..100000 : p \\in s \\/ n > 0",
    ] {
        loses(&[("M.tla", &at_one(test))], &cfg, 0, part);
    }
}

#[test]
fn a_time_limit_met_among_the_tried_elements_is_no_success() {
    let endless = "\\A i, j \\in 1..1000000 : i + j > 0";
    let cfg = format!("{VALUES}{CHECK}SYMMETRY Sym\n");
    for test in [
        format!("\\E p \\in P : p \\in s \\/ {endless}"),
        format!("ENABLED (\\E p \\in P : (p \\in s \\/ {endless}) /\\ s' = s)"),
    ] {
        let dir = Scratch::new();
        std::fs::write(dir.0.join("M.tla"), at_one(&test)).expect("module");
        std::fs::write(dir.0.join("M.cfg"), &cfg).expect("configuration");
        let stopped = dive_api::check_file(&CheckRequest {
            time_limit: BudgetSetting::Explicit(std::time::Duration::from_secs(1)),
            ..request(&dir, 1, false)
        })
        .expect("check")
        .to_json_with_exit_convention(ExitConvention::Tlc);
        assert_eq!(stopped["exit_code"], 5, "{stopped}");
    }
}

#[test]
fn a_value_that_a_tried_element_computes_still_prints_at_its_use() {
    let cfg = format!("{VALUES}{CHECK}");
    for (test, lines) in [
        (
            "LET v == PrintT(\"seen\") IN (\\E p \\in P : p \\in s \\/ v) /\\ v",
            1,
        ),
        (
            "LET v == PrintT(\"seen\") IN (\\E p \\in P : p \\in s \\/ v)",
            0,
        ),
        (
            "LET v == PrintT(\"seen\") IN (\\E p \\in P : p \\in s \\/ v) /\\ v /\\ v",
            1,
        ),
        (
            "LET v == Print(\"seen\", 1) IN (\\E p \\in P : p \\in s \\/ v = 1) /\\ v = 1",
            1,
        ),
        (
            "ENABLED (\\E p \\in P : (p \\in s \\/ PrintT(\"seen\")) /\\ s' = s)",
            0,
        ),
        (
            "LET v == PrintT(\"seen\") IN (CHOOSE p \\in P : p \\in s \\/ (v /\\ FALSE)) \\in s /\\ v",
            1,
        ),
    ] {
        let text = at_one(test);
        let files = [("M.tla", text.as_str())];
        keeps(&files, &cfg);
        for workers in [1, 4] {
            let reduced = run(&files, &format!("{cfg}SYMMETRY Sym\n"), workers, false);
            let printed = reduced["output"].as_array().expect("output").len();
            assert_eq!(printed, lines, "{test}: {reduced}");
        }
    }
}

#[test]
fn a_tried_element_changes_no_level_or_kept_value() {
    let cfg = format!("{VALUES}{CHECK}");
    for test in [
        "ENABLED (\\E p \\in P : (p \\in s \\/ TLCGet(\"level\") = 2) /\\ s' = s) /\\ TLCGet(\"level\") = 2",
        "LET c == Cardinality(SUBSET s) IN (\\E p \\in P : p \\in s \\/ c = 2) /\\ c = 2",
    ] {
        keeps(&[("M.tla", &at_one(test))], &cfg);
    }
}

#[test]
fn a_model_with_draws_or_registers_has_no_reduction_to_test() {
    let cfg = format!("{VALUES}{CHECK}");
    let text = |effect: &str| {
        module(&format!(
            "Init == s = {{}}\nNext == \\E p \\in P \\ s : {effect} /\\ s' = s \\cup {{p}}\nInv == TRUE"
        ))
    };
    loses(&[("M.tla", &text("TLCSet(1, 0)"))], &cfg, 0, "TLCSet");
    // A draw is refused beside `SYMMETRY`.
    let draws = text("RandomElement({1}) = 1");
    let report = run(
        &[("M.tla", &draws)],
        &format!("{cfg}SYMMETRY Sym\n"),
        1,
        false,
    );
    assert_eq!(report["exit_code"], 3, "{report}");
    assert!(
        report.to_string().contains("randomness under SYMMETRY"),
        "{report}"
    );
}

#[test]
fn a_tried_element_that_leaves_something_behind_ends_the_reduction() {
    let cfg = format!("{VALUES}{CHECK}");
    // A comparison that TLA+ leaves open is not an error of the model.
    loses(
        &[(
            "M.tla",
            &at_one("~({IF p \\in s THEN 0 - 1 ELSE \"a\" : p \\in P} \\X P \\subseteq Nat \\X P)"),
        )],
        &cfg,
        0,
        "",
    );
    // `UNCHANGED` of a variable that has another value warns, while a later
    // one has none.
    let text =
        at_one("ENABLED (\\E p \\in P : s' = {p} /\\ (p \\in s \\/ UNCHANGED s) /\\ w' = w)")
            .replace("VARIABLE s", "VARIABLES s, w")
            .replace("Init == s = {}", "Init == s = {} /\\ w = 0")
            .replace("s' = s \\cup {p}", "s' = s \\cup {p} /\\ w' = w");
    let warns = "an expression that warns for some element";
    loses(&[("M.tla", &text)], &cfg, 0, warns);
    // One whose value was discarded ends the reduction in a model that has
    // printed too.
    let printing = at_one(
        "PrintT(1) /\\ ~({IF p \\in s THEN 0 - 1 ELSE \"a\" : p \\in P} \\X P \\subseteq Nat \\X P)",
    );
    loses(&[("M.tla", &printing)], &cfg, 0, "");
}

#[test]
fn a_quantified_assignment_ends_the_reduction() {
    let text = |over: &str| {
        module(&format!(
            "Init == s = {{}}\nNext == \\E p \\in P \\ s : \\A q \\in {over} : s' = s \\cup {{p}}\nInv == TRUE"
        ))
    };
    let cfg = format!("{VALUES}{CHECK}");
    loses(
        &[("M.tla", &text("P"))],
        &cfg,
        0,
        "a \\A that sets variables",
    );
    keeps(&[("M.tla", &text("1..3"))], &cfg);
    // A `\A` whose body only tests is tried for each element instead.
    let guard = |last: &str| {
        module(&format!(
            "Init == s = {{}}\nNext == \\E p \\in P \\ s :\n  \
             /\\ \\A q \\in P : \\E n \\in 1..2 : IF Cardinality(s) # 1 THEN n = 1\n    \
                                          ELSE IF q \\in s THEN FALSE ELSE {last}\n  \
             /\\ s' = s \\cup {{p}}\nInv == TRUE"
        ))
    };
    keeps(&[("M.tla", &guard("TRUE"))], &cfg);
    fails(&[("M.tla", &guard("1 \\div 0 = 1"))], &cfg, BEHIND);
    // One later element ends the branch before another is reached.
    let second = module(
        "Init == s = <<>>\nNext == \\E p \\in P :\n  \
         /\\ \\A q \\in P : \\E n \\in 1..2 : IF Len(s) # 2 THEN n = 1\n    \
                                      ELSE IF q = s[1] THEN TRUE\n    \
                                      ELSE IF q = s[2] THEN 1 \\div 0 = 1 ELSE FALSE\n  \
         /\\ s' = Append(s, p)\nInv == TRUE",
    );
    fails(&[("M.tla", &second)], &cfg, BEHIND);
}

#[test]
fn an_assert_that_the_order_of_the_values_can_skip_is_met() {
    let one = |inv: &str| module(&format!("{GROW}Inv == Cardinality(s) = 1 => {inv}"));
    let cfg = format!("{VALUES}{CHECK}");
    // `p1` is tried first, so with the reduction only `p1` would be tested.
    let named = module(
        "Init == s = 0\nNext == s = 0 /\\ s' \\in P\n\
         Inv == s # 0 => \\E p \\in P : Assert(p = s, \"no\")",
    );
    fails(&[("M.tla", &named)], &cfg, BEHIND);
    // `p1` comes first and is in the kept `{p1}`, but not in `{p2}`.
    let seen = module(&format!(
        "{GROW}Inv == s # {{}} => \\E p \\in P : IF p \\in s THEN TRUE ELSE Assert(FALSE, \"seen\")"
    ));
    fails(&[("M.tla", &seen)], &cfg, BEHIND);
    keeps(
        &[("M.tla", &one("\\E p \\in P : Assert(p \\in P, \"no\")"))],
        &cfg,
    );
    // `Next` tries every element, so a failure is met in each state.
    let next = module(
        "Init == s = {}\nGrow(p) == s' = s \\cup {p} /\\ Assert(Cardinality(s) < 2, \"no\")\n\
         Next == \\E p \\in P \\ s : Grow(p)\nInv == TRUE",
    );
    fails(&[("M.tla", &next)], &cfg, FAILED);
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
fn the_reason_for_checking_without_a_view_holds_once_the_reduction_is_dropped() {
    let cfg = format!("{VALUES}{CHECK}VIEW Vw\n");
    let text = module(&format!(
        "{GROW}Inv == p1 \\in s => Cardinality(s) > 0\nVw == s"
    ));
    let files = [("M.tla", text.as_str())];
    loses(&files, &cfg, 0, "depends on p1");
    let checked = run(&files, &format!("{cfg}SYMMETRY Sym\n"), 1, false);
    assert_eq!(
        checked["view_liveness"]["uncertified"],
        "the VIEW certificate is not tried for a model that declares SYMMETRY"
    );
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
    loses(&[("M.tla", &text("Head(<<>>) = 1"))], &cfg, 255, BEHIND);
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
    loses(&[("M.tla", &behind("Head(<<>>) = 1"))], &cfg, 255, BEHIND);
    keeps(&[("M.tla", &behind("FALSE"))], &cfg);
}

/// The reason of a run whose reduced search ended with an evaluation error.
const FAILED: &str = "the search with it met an evaluation error";

#[test]
fn an_error_found_with_the_reduction_is_reported_without_it() {
    let cfg = format!("{VALUES}{CHECK}");
    let grows = |guard: &str| {
        format!("Init == s = {{}}\nNext == \\E p \\in P \\ s : {guard} /\\ s' = s \\cup {{p}}\n")
    };
    for (body, more) in [
        (
            format!("{GROW}Inv == Cardinality(s) = 2 => 1 \\div 0 = 1"),
            "",
        ),
        (
            format!("{GROW}Inv == Cardinality(s) = 2 => Assert(FALSE, s)"),
            "",
        ),
        (
            format!(
                "{}Inv == TRUE",
                grows("(Cardinality(s) = 1 => Head(<<>>) = p)")
            ),
            "",
        ),
        (
            format!(
                "{GROW}Inv == TRUE\nStep == [][Cardinality(s) = 1 => Assert(FALSE, \"step\")]_s"
            ),
            "PROPERTY Step\n",
        ),
        (
            format!("{GROW}Inv == TRUE\nCon == Cardinality(s) < 2 \\/ 1 \\div 0 = 1"),
            "CONSTRAINT Con\n",
        ),
    ] {
        let text = module(&body);
        let files = [("M.tla", text.as_str())];
        let cfg = format!("{cfg}{more}");
        fails(&files, &cfg, FAILED);
        // `--compat=tlc` keeps the reduction.
        let reduced = run(&files, &format!("{cfg}SYMMETRY Sym\n"), 1, true);
        assert_eq!(
            reduced["symmetry_use"]["effective"], "reduced",
            "{body}: {reduced}"
        );
        let report = run(&files, &format!("{cfg}SYMMETRY Sym\n"), 1, false);
        let full = run(&files, &cfg, 1, false);
        assert_eq!(report["statistics"], full["statistics"], "{body}: {report}");
        assert_eq!(
            report["counterexample"]["states"], full["counterexample"]["states"],
            "{body}: {report}"
        );
    }
    // Independent validation confirms such an error where the state is one
    // value, and refuses it where the state is a set of model values.
    for (error, exit) in [("1 \\div 0 = 1", 255), ("Assert(FALSE, \"no\")", 14)] {
        let text = module(&format!(
            "Init == s = 0\nNext == s = 0 /\\ s' \\in P\nInv == s # 0 => {error}"
        ));
        let files = [("M.tla", text.as_str())];
        fails(&files, &cfg, FAILED);
        let report = run(&files, &format!("{cfg}SYMMETRY Sym\n"), 1, false);
        let trace = &report["counterexample"];
        assert_eq!(report["exit_code"], exit, "{report}");
        assert_eq!(trace["validation"], "valid", "{report}");
    }
}

#[test]
fn an_error_in_a_model_with_effects_prints_each_line_once() {
    // The lines are those of the search that is reported.
    let cfg = format!("{VALUES}{CHECK}");
    for effect in ["PrintT(Cardinality(s))", "TLCSet(1, 0)"] {
        let text = module(&format!(
            "{GROW}Inv == {effect} /\\ (Cardinality(s) = 2 => 1 \\div 0 = 1)"
        ));
        let files = [("M.tla", text.as_str())];
        for symmetry in ["", "SYMMETRY Sym\n"] {
            for workers in [1, 4] {
                let report = run(&files, &format!("{cfg}{symmetry}"), workers, false);
                assert_eq!(report["verdict"], "evaluation-error", "{report}");
                assert_eq!(report["counterexample"]["validation"], "valid", "{report}");
                let lines = if effect.starts_with("PrintT") {
                    serde_json::json!(["0", "1", "1", "1", "2"])
                } else {
                    serde_json::json!([])
                };
                assert_eq!(report["output"], lines, "{report}");
            }
        }
    }
}

#[test]
fn a_reduced_search_that_prints_shows_each_line_once() {
    let text = module(&format!("{GROW}Inv == PrintT(Cardinality(s))"));
    let cfg = format!("{VALUES}{CHECK}SYMMETRY Sym\n");
    for workers in [1, 4] {
        let report = run(&[("M.tla", &text)], &cfg, workers, false);
        assert_eq!(report["symmetry_use"]["effective"], "reduced", "{report}");
        let output = serde_json::json!(["0", "1", "2", "3"]);
        assert_eq!(report["output"], output, "{report}");
    }
}

#[test]
fn a_limit_met_after_an_error_keeps_the_error_in_a_note() {
    // The reduced search meets the error at its third state. The other one
    // has three states before it that differ only by the permuted value.
    let text = module(&format!("{GROW}Inv == Cardinality(s) = 2 => 1 \\div 0 = 1"));
    let dir = Scratch::new();
    std::fs::write(dir.0.join("M.tla"), text).expect("module");
    std::fs::write(
        dir.0.join("M.cfg"),
        format!("{VALUES}{CHECK}SYMMETRY Sym\n"),
    )
    .expect("configuration");
    let report = dive_api::check_file(&CheckRequest {
        max_states: Some(3),
        ..request(&dir, 1, false)
    })
    .expect("check")
    .to_json_with_exit_convention(ExitConvention::Tlc);
    assert_eq!(report["symmetry_use"]["effective"], "unreduced", "{report}");
    assert_eq!(report["exit_code"], 5, "{report}");
    let notes = report["notes"].as_array().expect("notes");
    assert!(
        notes.iter().any(|n| n.as_str().is_some_and(|n| {
            n.starts_with("An earlier search, with SYMMETRY, met an evaluation error that this one")
        })),
        "{report}"
    );
}
