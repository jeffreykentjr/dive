//! The text report of a simulation names what is wrong and prints the
//! behavior as `dive check` does (issue #2951).

#![allow(clippy::panic, reason = "test setup")]

use dive_api::{SimulateRequest, simulate_file};

/// The text report of `body` under `cfg`, and the exit code.
fn human(name: &str, body: &str, cfg: &str) -> (String, u8) {
    let dir = std::env::temp_dir().join(format!(
        "dive-simulate-output-{name}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e}"));
    let file = dir.join("M.tla");
    let module = format!("---- MODULE M ----\nEXTENDS Integers\n{body}\n====\n");
    std::fs::write(&file, module).unwrap_or_else(|e| panic!("{e}"));
    std::fs::write(dir.join("M.cfg"), cfg).unwrap_or_else(|e| panic!("{e}"));
    let mut request = SimulateRequest::default();
    request.file = file;
    request.seed = Some(1);
    request.depth = Some(10);
    request.traces = 5;
    let report = simulate_file(&request).unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(dir);
    (report.render_human(), report.exit_code())
}

fn shows(name: &str, body: &str, cfg: &str, exit: u8, expected: &str) {
    let (text, code) = human(name, body, cfg);
    assert!(text.contains(expected), "{text}");
    assert_eq!(code, exit, "{text}");
}

const COUNTER: &str = "VARIABLE n
Init == n = 0
Next == n < 2 /\\ n' = n + 1
Inv == n < 2
Small == n < 0
Spec == Init /\\ [][Next]_n /\\ WF_n(Next)
Even == [][n' # 2]_n
Ends == <>(n = 5)
Stays == [](n = 1 => [](n = 1))";

#[test]
fn an_invariant_is_named_with_the_behavior_that_violates_it() {
    shows(
        "invariant",
        COUNTER,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        10,
        "\
Error: Invariant Inv is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
n = 0

State 2: <Next line 5, col 9 to line 5, col 27 of module M>
n = 1

State 3: <Next line 5, col 9 to line 5, col 27 of module M>
n = 2
",
    );
    shows(
        "initial",
        COUNTER,
        "INIT Init\nNEXT Next\nINVARIANT Small\n",
        10,
        "Error: Invariant Small is violated by the initial state:\nn = 0\n",
    );
}

#[test]
fn a_check_without_a_value_is_named_with_the_behavior_that_leads_to_it() {
    let body = format!("{COUNTER}\nBad == n < 2 \\/ n + \"1\" = 3");
    let (text, exit) = human("value", &body, "INIT Init\nNEXT Next\nINVARIANT Bad\n");
    assert_eq!(exit, 13, "{text}");
    for expected in [
        "evaluation-error: invariant Bad has no value in state 3: ",
        "\
Error: The behavior up to this point is:
State 1: <Initial predicate>
n = 0

State 2: <Next line 5, col 9 to line 5, col 27 of module M>
n = 1

State 3: <Next line 5, col 9 to line 5, col 27 of module M>
n = 2
",
    ] {
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn a_deadlock_and_a_violated_step_property_are_named() {
    shows(
        "deadlock",
        COUNTER,
        "INIT Init\nNEXT Next\n",
        11,
        "\
Error: Deadlock reached.
Error: The behavior up to this point is:
State 1: <Initial predicate>
n = 0
",
    );
    shows(
        "step",
        COUNTER,
        "SPECIFICATION Spec\nPROPERTY Even\n",
        10,
        "\
Error: Action property Even is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
n = 0
",
    );
}

#[test]
fn a_variable_without_a_value_is_named_with_the_state_that_lacks_it() {
    let body = "VARIABLES x, y
Init == x = 0 /\\ y = 0
A == x = 0 /\\ x' = 1 /\\ y' = 5
B == x = 1 /\\ x' = 2
Next == A \\/ B";
    shows(
        "unset",
        body,
        "INIT Init\nNEXT Next\n",
        13,
        "\
evaluation-error: Successor state is not completely specified by action B of the next-state relation. The following variable is not defined: y.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ x = 0
/\\ y = 0

State 2: <A line 5, col 6 to line 5, col 30 of module M>
/\\ x = 1
/\\ y = 5

State 3: <B line 6, col 6 to line 6, col 20 of module M>
/\\ x = 2
/\\ y = null
",
    );
    shows(
        "unset-initial",
        "VARIABLES x, y\nInit == x = 0\nNext == UNCHANGED <<x, y>>",
        "INIT Init\nNEXT Next\n",
        13,
        "\
evaluation-error: current state is not a legal state
While working on the initial state:
/\\ x = 0
/\\ y = null
",
    );
}

#[test]
fn an_evaluation_error_shows_the_behavior_before_it() {
    shows(
        "error",
        "VARIABLE n\nInit == n = 2\nNext == n' = 4 \\div n - 1",
        "INIT Init\nNEXT Next\n",
        13,
        "\
Error: The behavior up to this point is:
State 1: <Initial predicate>
n = 2

State 2: <Next line 5, col 9 to line 5, col 25 of module M>
n = 1
",
    );
}

#[test]
fn a_temporal_property_is_named_with_the_way_the_behavior_goes_on() {
    shows(
        "stutter",
        COUNTER,
        "SPECIFICATION Spec\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n",
        10,
        "\
State 3: <Next line 5, col 9 to line 5, col 27 of module M>
n = 2

State 4: Stuttering
",
    );
    shows(
        "prefix",
        COUNTER,
        "SPECIFICATION Spec\nPROPERTY Stays\nCHECK_DEADLOCK FALSE\n",
        10,
        "\
Temporal property Stays was violated.
State 1: <Initial predicate>
n = 0
",
    );
    shows(
        "loop",
        "VARIABLE n\nInit == n = 0\nUp == n = 0 /\\ n' = 1\nDown == n = 1 /\\ n' = 0\nNext == Up \\/ Down\nSpec == Init /\\ [][Next]_n /\\ WF_n(Next)\nEnds == <>(n = 5)",
        "SPECIFICATION Spec\nPROPERTY Ends\n",
        10,
        "\
Temporal property Ends was violated.
State 1: <Initial predicate>
n = 0

State 2: <Up line 5, col 7 to line 5, col 21 of module M>
n = 1

Back to state 1: <Down line 6, col 9 to line 6, col 23 of module M>
",
    );
}
