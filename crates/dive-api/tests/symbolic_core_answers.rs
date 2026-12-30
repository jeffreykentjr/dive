//! What Core decides inside a symbolic check: it keeps within the limits of
//! the run, and the row says that the answer is Core's.

use std::path::PathBuf;
use std::time::{Duration, Instant};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, Row, Status, Strategy, render_human,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Directory {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-symbolic-core-answers-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn check(
        &self,
        (module, config): (&str, &str),
        strategy: Strategy,
        limit: u64,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let (tla, cfg) = (self.0.join("M.tla"), self.0.join("M.cfg"));
        std::fs::write(&tla, module)?;
        std::fs::write(&cfg, config)?;
        let mut request = CheckRequest::new(tla, cfg, strategy);
        request.budget.time_limit = Some(Duration::from_secs(limit));
        let mut rows = Vec::new();
        let Outcome::Done(status) = symbolic::check(&request, &mut |row| rows.push(row.clone()))?
        else {
            return Err("handed to Core".into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }
}

fn text<'a>(row: &'a Row, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

fn strategies() -> [Strategy; 3] {
    [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
    ]
}

/// `2^cells` initial states, of which one meets a division by zero in the
/// state after it. A symbolic engine reads them all as one set. Core visits
/// each to confirm the error.
fn table(cells: u32, invariant: &str) -> (String, String) {
    (
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES s, n\n\
             TypeOK == s \\in [1..{cells} -> BOOLEAN] /\\ n \\in 0..2\n\
             Init == s \\in [1..{cells} -> BOOLEAN] /\\ n = 0\n\
             Next == n < 2 /\\ n' = n + 1 /\\ s' = s\n\
             Full(k) == n = k /\\ \\A i \\in 1..{cells} : s[i]\n\
             Fails == Full(1) => (1 \\div (n - 1)) = 1\n\
             Spared == Full(9) => (1 \\div (n - 1)) = 1\n\
             NeverFull == ~Full(1)\n====\n"
        ),
        format!(
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\nINVARIANT {invariant}\n"
        ),
    )
}

/// One initial state, and `2^cells` states before the one that divides by
/// zero. `compiled` refuses more than 100,000 initial states, and asks Core
/// about the division before it searches.
fn climb(cells: u32) -> (String, String) {
    (
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES s, n\n\
             TypeOK == s \\in [1..{cells} -> BOOLEAN] /\\ n \\in 0..1\n\
             Init == s = [i \\in 1..{cells} |-> FALSE] /\\ n = 0\n\
             Next == \\E i \\in 1..{cells} : s' = [s EXCEPT ![i] = TRUE] /\\ n' = n\n\
             Fails == (\\A i \\in 1..{cells} : s[i]) => (1 \\div n) = 1\n====\n"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\nINVARIANT Fails\n"
            .to_owned(),
    )
}

#[test]
fn a_confirmation_that_outlasts_the_time_limit_stops_the_run() -> Checked {
    let dir = Directory::new("outlasts")?;
    for strategy in strategies() {
        let compiled = matches!(strategy, Strategy::Compiled { .. });
        let model = |cells| {
            if compiled {
                climb(cells)
            } else {
                table(cells, "Fails")
            }
        };
        // With time enough, Core confirms the error of the small model.
        let (module, config) = model(3);
        let (status, row) = dir.check((&module, &config), strategy.clone(), 120)?;
        assert_eq!(status, Status::Violation, "{strategy:?}: {row:?}");
        assert_eq!(text(&row, "witness_strategy"), Some("core"), "{row:?}");

        let (module, config) = model(24);
        let started = Instant::now();
        let (status, row) = dir.check((&module, &config), strategy.clone(), 5)?;
        assert_eq!(status, Status::Stopped, "{strategy:?}: {row:?}");
        assert_eq!(text(&row, "verdict"), Some("stopped"), "{row:?}");
        assert_eq!(text(&row, "reason"), Some("time limit"), "{row:?}");
        for key in ["witness_strategy", "trace", "tlc_code"] {
            assert!(row.get(key).is_none(), "{strategy:?}: {row:?}");
        }
        // The stop is the run's own, not one of Core much later.
        assert!(started.elapsed() < Duration::from_secs(20), "{strategy:?}");
    }
    Ok(())
}

#[test]
fn an_error_that_core_confirms_is_marked_and_a_finding_of_the_engine_is_not() -> Checked {
    let dir = Directory::new("marked")?;
    for strategy in strategies() {
        let compiled = matches!(strategy, Strategy::Compiled { .. });
        for (invariant, status, verdict, found_by) in [
            (
                "Fails",
                Status::Violation,
                Some("evaluation-error"),
                Some("core"),
            ),
            (
                "NeverFull",
                Status::Violation,
                Some("invariant-violation"),
                compiled.then_some("compiled"),
            ),
            ("Spared", Status::Success, None, None),
        ] {
            let (module, config) = table(3, invariant);
            let (ended, row) = dir.check((&module, &config), strategy.clone(), 120)?;
            let at = format!("{strategy:?} {invariant}: {row:?}");
            assert_eq!(ended, status, "{at}");
            if let Some(verdict) = verdict {
                assert_eq!(text(&row, "verdict"), Some(verdict), "{at}");
                assert_eq!(row.get("trace_validated"), Some(&Json::from(true)), "{at}");
            }
            assert_eq!(text(&row, "witness_strategy"), found_by, "{at}");
            let line = found_by.map(|name| format!("Found by: {name}\n"));
            let shown = render_human(&row);
            assert_eq!(
                line.as_ref().is_some_and(|line| shown.contains(line)),
                shown.contains("Found by"),
                "{shown}"
            );
            assert_eq!(shown.contains("Found by"), found_by.is_some(), "{shown}");
        }
    }
    Ok(())
}

/// The evaluator of Core decides these before or without a search.
#[test]
fn an_answer_of_the_evaluator_is_marked() -> Checked {
    let dir = Directory::new("evaluator")?;
    let behavior = "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nOk == x \\in 0..1\n";
    let search = "INIT Init\nNEXT Next\nINVARIANT Ok\n";
    for (premise, extra, config, status, found_by) in [
        // No behavior: Core evaluates the assumptions, whatever they give.
        ("1 = 1", "", "", Status::Success, Some("core")),
        ("1 = 2", "", "", Status::Violation, Some("core")),
        // An assumption without a value. A false one the engine finds itself.
        (
            "1 \\div 0 = 1",
            behavior,
            search,
            Status::Violation,
            Some("core"),
        ),
        ("1 = 2", behavior, search, Status::Violation, None),
        ("1 = 1", behavior, search, Status::Success, None),
    ] {
        let module =
            format!("---- MODULE M ----\nEXTENDS Naturals\n{extra}ASSUME {premise}\n====\n");
        for strategy in strategies() {
            let (ended, row) = dir.check((&module, config), strategy.clone(), 120)?;
            let at = format!("{strategy:?} {premise}: {row:?}");
            assert_eq!(ended, status, "{at}");
            assert_eq!(text(&row, "witness_strategy"), found_by, "{at}");
        }
    }
    Ok(())
}
