//! The symbolic strategies call the pinned `Bits.class` override that TLC
//! loads, never the placeholder body of `Bits!And` (#2074). The models and
//! their TLC goldens are in the `bits-override` corpus.

use std::path::PathBuf;

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, PathReceipt, Row, Status, Strategy};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// The row of `strategy` on a model of the corpus, whose class file must sit
/// beside its module.
fn row_of(name: &str, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/bits-override/specifications")
        .join(name);
    let request = CheckRequest::new(
        folder.join(format!("{name}.tla")),
        folder.join(format!("{name}.cfg")),
        strategy,
    );
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no row: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn path() -> Strategy {
    Strategy::symbolic_path(vec![4], None, PathReceipt::default())
}

fn count(row: &Row, key: &str) -> Option<i64> {
    row.get(key)
        .and_then(Json::as_int)
        .and_then(|value| i64::try_from(value).ok())
}

/// The placeholder body satisfies the invariant; the override violates it.
#[test]
fn a_violation_only_the_override_shows_is_found() -> Checked {
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::auto(1),
        path(),
    ] {
        let (status, row) = row_of("BitsViolated", strategy.clone())?;
        assert_eq!(status, Status::Violation, "{strategy:?}: {row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{strategy:?}: {row:?}"
        );
    }
    Ok(())
}

/// The counts are the pinned TLC's, as in the corpus golden.
#[test]
fn successors_come_from_the_override() -> Checked {
    for strategy in [Strategy::Symbolic, Strategy::compiled(1), Strategy::auto(1)] {
        let (status, row) = row_of("BitsTyped", strategy.clone())?;
        assert_eq!(status, Status::Success, "{strategy:?}: {row:?}");
        assert_eq!(count(&row, "distinct"), Some(10), "{strategy:?}: {row:?}");
        assert_eq!(count(&row, "generated"), Some(14), "{strategy:?}: {row:?}");
    }
    for name in ["BitsState", "BitsTyped"] {
        let (status, row) = row_of(name, path())?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
    }
    Ok(())
}
