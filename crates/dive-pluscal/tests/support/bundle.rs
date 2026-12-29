//! Reads test fixtures from the bundles that
//! `scripts/pluscal_fixture_bundles.py` writes.
use std::io::{Error, ErrorKind, Result};
use std::path::Path;

/// The line before each file is this, its length in bytes, and its path.
const MARK: &str = "=== ";

/// Reads the fixture `fixtures/NAME/PATH` from `fixtures/NAME.bundle`.
pub fn read_to_string(path: impl AsRef<Path>) -> Result<String> {
    let path = path.as_ref();
    let missing = || {
        Error::new(
            ErrorKind::NotFound,
            format!("no fixture {}", path.display()),
        )
    };
    for folder in path.ancestors().skip(1) {
        let bundle = folder.with_extension("bundle");
        if folder.file_name().is_some() && bundle.is_file() {
            let name = path.strip_prefix(folder).map_err(|_| missing())?;
            return find(&std::fs::read_to_string(&bundle)?, name)
                .map_err(|what| {
                    let what = format!("{}: {what}", bundle.display());
                    Error::new(ErrorKind::InvalidData, what)
                })?
                .ok_or_else(missing);
        }
    }
    Err(missing())
}

/// The file `name` of `bundle`.
fn find(bundle: &str, name: &Path) -> std::result::Result<Option<String>, &'static str> {
    // The first line says what the file is.
    let (_, mut rest) = bundle.split_once('\n').ok_or("empty bundle")?;
    while !rest.is_empty() {
        let (header, files) = rest.split_once('\n').ok_or("no file header")?;
        let (length, path) = header
            .strip_prefix(MARK)
            .and_then(|header| header.split_once(' '))
            .ok_or("no file header")?;
        let length = length.parse().map_err(|_| "no file length")?;
        let (text, after) = files.split_at_checked(length).ok_or("wrong length")?;
        rest = after.strip_prefix('\n').ok_or("wrong length")?;
        if Path::new(path) == name {
            return Ok(Some(text.to_owned()));
        }
    }
    Ok(None)
}
