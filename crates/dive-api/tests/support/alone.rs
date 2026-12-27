//! A test that needs a process of its own.

/// Set in the process that runs one test alone.
const ALONE: &str = "DIVE_TEST_ALONE";

/// Whether this process runs only `test`, its path in this program. If not,
/// runs `test` in a process of its own and checks that it passed: a memory
/// budget covers the whole process, and `cargo test` runs the other tests of
/// a program as threads of one process.
pub fn alone(test: &str) -> std::io::Result<bool> {
    if std::env::var_os(ALONE).is_some() {
        return Ok(true);
    }
    let child = std::process::Command::new(std::env::current_exe()?)
        .args(["--exact", test])
        .env(ALONE, "1")
        .output()?;
    let output = String::from_utf8_lossy(&child.stdout);
    assert!(
        child.status.success() && output.contains("1 passed"),
        "{output}{}",
        String::from_utf8_lossy(&child.stderr)
    );
    Ok(false)
}
