//! An initial predicate with a chain of `LET` values, each of which uses the
//! one before it twice, has a plan and an evaluation that grow with the number
//! of values, not with the number of uses (#2873).

use std::fmt::Write;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// The exit code and output of `dive check` for `init` and `inv`.
fn check(
    name: &str,
    init: &str,
    inv: &str,
) -> Result<(Option<i32>, String), Box<dyn std::error::Error>> {
    check_within("60s", name, init, inv)
}

/// [`check`] with a time limit.
fn check_within(
    limit: &str,
    name: &str,
    init: &str,
    inv: &str,
) -> Result<(Option<i32>, String), Box<dyn std::error::Error>> {
    let folder =
        Folder(std::env::temp_dir().join(format!("dive-init-let-{name}-{}", std::process::id())));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\n\
             Init ==\n  {init}\nNext == UNCHANGED <<x, y>>\nInv == {inv}\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--workers", "1", "--time-limit", limit])
        .output()?;
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    Ok((output.status.code(), text))
}

/// `LET v0 == first, v1 == (v0 + v0) % 7, ...` with `n` values.
fn chain(first: &str, n: usize) -> Result<String, std::fmt::Error> {
    let mut text = format!("LET v0 == {first}\n");
    for i in 1..n {
        let j = i - 1;
        writeln!(text, "      v{i} == (v{j} + v{j}) % 7")?;
    }
    Ok(text)
}

/// The last value of a chain of `n` values that starts with `first`.
fn last(first: u32, n: usize) -> u32 {
    (1..n).fold(first, |v, _| (v + v) % 7)
}

#[test]
fn a_chain_of_let_values_in_init_is_checked() -> TestResult {
    for n in [2, 20, 60] {
        let (v, end) = (n - 1, last(2, n));
        let values = chain("x + 1", n)?;
        let bound = chain("x + m", n)?;
        let computed = chain("x + m[2]", n)?;
        for (name, init) in [
            (
                "after",
                format!(r"x \in 0..2 /\ y = 0 /\ {values} IN v{v} = {end}"),
            ),
            // The values are those of the candidate for `x`.
            (
                "inside",
                format!(r"y = 0 /\ {values} IN x \in 0..2 /\ v{v} = {end}"),
            ),
            (
                "both",
                format!(r"y = 0 /\ {values} IN (x \in {{0}} \/ x \in {{1, 2}}) /\ v{v} = {end}"),
            ),
            // The values are also those of `m`: 3 is `x = 1` with `m = 2`.
            (
                "bound",
                format!(
                    r"y = 0 /\ \E m \in 1..2 : {bound} IN x \in 0..1 /\ v{v} = {}",
                    last(3, n)
                ),
            ),
            // `m` is a tuple computed for each `y`: 3 is `x = 1` with `m[2] = 2`.
            (
                "computed",
                format!(
                    r"y \in 0..1 /\ \E m \in {{<<y, i>> : i \in 1..2}} : {computed} IN x \in 0..1 /\ v{v} = {}",
                    last(3, n)
                ),
            ),
            // The query reads `x` as the current state.
            (
                "query",
                format!(
                    r"x \in 0..2 /\ y = 0 /\ {values} IN v{v} = {end} /\ ENABLED (x' = 0 /\ v{v} = {end})"
                ),
            ),
            (
                "query-first",
                format!(
                    r"x \in 0..2 /\ y = 0 /\ {values} IN ENABLED (x' = 0 /\ v{v} = {end}) /\ v{v} = {end}"
                ),
            ),
        ] {
            for (inv, exit) in [("x = 1", 0), ("x # 1", 12)] {
                let name = format!("{name}-{n}-{exit}");
                let (code, text) = check(&name, &init, inv)?;
                assert_eq!(code, Some(exit), "{name}: {text}");
            }
        }
    }
    Ok(())
}

/// The time limit also ends the compilation of a plan that grows without end.
#[test]
fn a_time_limit_stops_a_plan_that_grows() -> TestResult {
    let mut chain = "LET v0 == {x}\n".to_owned();
    for i in 1..40 {
        let j = i - 1;
        writeln!(chain, r"      v{i} == v{j} \X v{j}")?;
    }
    let init = format!(r"y = 0 /\ {chain} IN x \in 0..2 /\ v39 # {{}}");
    let start = std::time::Instant::now();
    let (code, text) = check_within("50ms", "grows", &init, "x < 9")?;
    assert_eq!(code, Some(5), "{text}");
    assert!(
        start.elapsed() < std::time::Duration::from_secs(20),
        "{text}"
    );
    Ok(())
}
