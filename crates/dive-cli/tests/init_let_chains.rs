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

/// A chain of `n` functions with the domain `domain`, where the elements of
/// each one are `element` with `@` for the function before it.
fn functions(
    domain: &str,
    first: &str,
    element: &str,
    n: usize,
) -> Result<String, std::fmt::Error> {
    let mut text = format!("LET v0 == [{domain} |-> {first}]\n");
    for i in 1..n {
        let element = element.replace('@', &format!("v{}", i - 1));
        writeln!(text, "      v{i} == [{domain} |-> {element}]")?;
    }
    Ok(text)
}

/// The values can be functions: each element that is asked for is evaluated
/// once for each candidate (#2905).
#[test]
fn a_chain_of_functions_in_init_is_checked() -> TestResult {
    for n in [2, 20, 60] {
        let (v, end) = (n - 1, last(2, n));
        let one = functions(r"k \in 1..2", "x + k", "(@[k] + @[k]) % 7", n)?;
        let ring = functions(r"i \in 0..3", "x + i", "(@[i] + @[(i + 1) % 4]) % 5", n)?;
        let ends = (1..n).fold([1_u32, 2, 3, 4], |f, _| {
            std::array::from_fn(|i| (f[i] + f[(i + 1) % 4]) % 5)
        });
        let (first, second) = (ends[0], ends[1]);
        let two = functions(
            r"a \in 1..2, b \in {x}",
            "a + b",
            "(@[a, b] + @[a, b]) % 7",
            n,
        )?;
        let nested = functions(
            r"a \in 1..2",
            r"[b \in 1..2 |-> x + a]",
            r"[b \in 1..2 |-> (@[a][b] + @[a][b]) % 7]",
            n,
        )?;
        for (name, init) in [
            (
                "function",
                format!(r"y = 0 /\ {one} IN x \in 0..2 /\ v{v}[1] = {end}"),
            ),
            (
                "function-after",
                format!(r"x \in 0..2 /\ y = 0 /\ {one} IN v{v}[1] = {end}"),
            ),
            (
                "function-bound",
                format!(
                    r"y = 0 /\ \E m \in 1..1 : {} IN x \in 0..2 /\ v{v}[m] = {end}",
                    one.replace("x + k", "x + m")
                ),
            ),
            (
                "function-ring",
                format!(
                    r"y = 0 /\ {ring} IN x \in {{1}} /\ v{v}[0] = {first} /\ v{v}[1] = {second}"
                ),
            ),
            (
                "function-two",
                format!(r"y = 0 /\ {two} IN x \in 0..2 /\ v{v}[1, x] = {end}"),
            ),
            (
                "function-nested",
                format!(r"y = 0 /\ {nested} IN x \in 0..2 /\ v{v}[1][2] = {end}"),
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

/// The same chains in a state invariant, which the replay evaluates too, with
/// elements of each kind.
#[test]
fn a_chain_of_functions_in_an_invariant_is_checked() -> TestResult {
    for (first, element, end) in [
        ("x + k", "(@[k] + @[k]) % 7", "[1] < 7"),
        (
            "<<x, k>>",
            "<<(@[k][1] + @[k][2]) % 7, @[k][1]>>",
            "[1][1] < 7",
        ),
        (
            "[a |-> x, b |-> k]",
            "[a |-> (@[k].a + @[k].b) % 7, b |-> @[k].a]",
            "[1].a < 7",
        ),
        (
            "{x, k}",
            r"(@[k] \cup {k}) \cap (@[k] \cup {9})",
            r"[1] # {}",
        ),
        (
            r"[j \in 1..2 |-> x + k + j]",
            r"[j \in 1..2 |-> (@[k][j] + @[k][3 - j]) % 7]",
            "[1][2] < 7",
        ),
    ] {
        let chain = functions(r"k \in 1..2", first, element, 60)?;
        for (inv, exit) in [
            (format!("{chain} IN v59{end}"), 0),
            (format!("~({chain} IN v59{end})"), 12),
        ] {
            let (code, text) = check(&format!("inv-{exit}"), r"x \in 0..2 /\ y = 0", &inv)?;
            assert_eq!(code, Some(exit), "{inv}: {text}");
            assert!(!text.contains("not independently"), "{text}");
        }
    }
    Ok(())
}

/// Many functions, each applied twice, take time in proportion to their
/// number.
#[test]
fn many_functions_in_an_invariant_are_checked() -> TestResult {
    let inv =
        r"~(\A i \in 1..20000 : LET f == [k \in Nat |-> k + i + x] IN f[1] = f[1] /\ f[2] > i)";
    let (code, text) = check("many", r"x \in 0..2 /\ y = 0", inv)?;
    assert_eq!(code, Some(12), "{text}");
    Ok(())
}

/// An element without a value is an error only where something asks for it.
#[test]
fn an_element_that_nothing_asks_for_is_not_evaluated() -> TestResult {
    let first = r"IF k = 2 THEN 1 \div 0 ELSE x + k";
    for n in [1, 2, 20] {
        let chain = functions(r"k \in 1..2", first, "(@[k] + @[k]) % 7", n)?;
        for (k, exit) in [(1, 0), (2, 75)] {
            let init = format!(r"y = 0 /\ {chain} IN x \in 0..2 /\ v{}[{k}] < 9", n - 1);
            let (code, text) = check(&format!("unread-{n}-{k}"), &init, "x < 9")?;
            assert_eq!(code, Some(exit), "{n} values, element {k}: {text}");
        }
    }
    Ok(())
}

/// An argument outside the domain is TLC's error, also at the end of a long
/// chain, where the message shows the function.
#[test]
fn an_argument_outside_the_domain_of_a_chain_is_an_error() -> TestResult {
    for n in [2, 20, 60] {
        let chain = functions(r"k \in 1..2", "x + k", "(@[k] + @[k]) % 7", n)?;
        let init = format!(r"y = 0 /\ {chain} IN x \in 0..2 /\ v{}[3] < 9", n - 1);
        let (code, text) = check(&format!("outside-{n}"), &init, "x < 9")?;
        assert_eq!(code, Some(75), "{n} values: {text}");
        assert!(text.contains("which is not in its domain"), "{text}");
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

/// The time limit ends a check of an invariant with a chain of functions or
/// sets, also where the invariant is false (#2932).
#[test]
fn a_time_limit_stops_a_chain_in_an_invariant() -> TestResult {
    let functions = (
        r"[k \in Nat |-> x + k]",
        r"[k \in Nat |-> (@[k + 1] + @[k + 2]) % 7]",
    );
    let (products, function_sets) = (("{x}", r"@ \X @"), ("{x}", "[@ -> @]"));
    // Products and sets of functions are checked to the end: each value is
    // read once.
    for (name, (first, next), claim, code) in [
        ("functions", functions, "[1] < 9", 5),
        ("functions-false", functions, "[1] > 9", 5),
        ("products", products, " # {}", 0),
        ("products-false", products, " = {}", 12),
        ("function-sets", function_sets, " # {}", 0),
        ("function-sets-false", function_sets, " = {}", 12),
    ] {
        let mut chain = format!("LET v0 == {first}\n");
        for i in 1..60 {
            let value = next.replace('@', &format!("v{}", i - 1));
            writeln!(chain, "      v{i} == {value}")?;
        }
        let folder = Folder(
            std::env::temp_dir().join(format!("dive-invariant-let-{name}-{}", std::process::id())),
        );
        fs::create_dir_all(&folder.0)?;
        fs::write(
            folder.0.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 1\n\
                 Next == UNCHANGED x\nInv == {chain}  IN v59{claim}\n====\n"
            ),
        )?;
        fs::write(
            folder.0.join("M.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )?;
        let mut child = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(["check", "M.tla", "--exit-codes", "tlc"])
            .args(["--workers", "1", "--time-limit", "1s"])
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()?;
        let start = std::time::Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if start.elapsed() > std::time::Duration::from_secs(20) {
                child.kill()?;
                child.wait()?;
                return Err(format!("{name}: still running after 20 s").into());
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        };
        assert_eq!(status.code(), Some(code), "{name}");
    }
    Ok(())
}
