//! The text of a temporal counterexample: TLA+ states with the action into
//! each one, and how the behavior goes on (issue #2953).

use crate::core_final::Files;
use dive_runtime::CheckOptions;

fn human(module: &str, cfg: &str, workers: usize) -> String {
    let mut options = CheckOptions::dive(0);
    options.workers = workers;
    dive_api::check_file(&Files::new(module, cfg).request(&options))
        .map_or_else(|error| error.to_string(), |report| report.render_human())
}

/// The counterexample ends in `behavior`, whatever the number of workers.
fn shows(module: &str, cfg: &str, behavior: &str) {
    for workers in [1, 4] {
        let text = human(module, cfg, workers);
        assert!(text.contains(behavior), "{text}");
        assert!(!text.contains("State 1: {"), "{text}");
    }
}

#[test]
fn a_loop_names_each_action_and_the_closing_step() {
    shows(
        "---- MODULE M ----
EXTENDS Naturals
VARIABLES lamp, seen
vars == <<lamp, seen>>
Init == lamp = \"off\" /\\ seen = {}
On == lamp = \"off\" /\\ lamp' = \"on\" /\\ seen' = {1, 2}
Off == lamp = \"on\" /\\ lamp' = \"off\" /\\ UNCHANGED seen
Next == On \\/ Off
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Broken == <>(lamp = \"broken\")
====
",
        "SPECIFICATION Spec\nPROPERTY Broken\n",
        "\
State 1: <Initial predicate>
/\\ seen = {}
/\\ lamp = \"off\"

State 2: <On line 6, col 7 to line 6, col 52 of module M>
/\\ seen = {1, 2}
/\\ lamp = \"on\"

State 3: <Off line 7, col 8 to line 7, col 53 of module M>
/\\ seen = {1, 2}
/\\ lamp = \"off\"

Back to state 2: <On line 6, col 7 to line 6, col 52 of module M>
",
    );
}

#[test]
fn a_behavior_that_stops_ends_in_stuttering() {
    shows(
        "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Ends == <>(x = 5)
====
",
        "SPECIFICATION Spec\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n",
        "\
State 1: <Initial predicate>
x = 0

State 2: <Next line 5, col 9 to line 5, col 27 of module M>
x = 1

State 3: Stuttering
",
    );
}

#[test]
fn a_loop_that_closes_on_the_view_shows_the_state_it_reaches() {
    shows(
        "---- MODULE M ----
EXTENDS Naturals
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = h + 1
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
View == x
Never == []<>(x = 2)
====
",
        "SPECIFICATION Spec\nPROPERTY Never\nVIEW View\n",
        "\
State 1: <Initial predicate>
/\\ h = 0
/\\ x = 0

State 2: <Next line 6, col 9 to line 6, col 32 of module M>
/\\ h = 1
/\\ x = 1

Then a state with the VIEW of state 1: <Next line 6, col 9 to line 6, col 32 of module M>
/\\ h = 2
/\\ x = 0

Back to state 1.
",
    );
}

#[test]
fn a_prefix_that_no_behavior_can_repair_names_its_actions() {
    shows(
        "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x < 2 /\\ x' = x + 1
Reset == x = 2 /\\ x' = 0
Next == Up \\/ Reset
Spec == Init /\\ [][Next]_x
Stays == [](x = 1 => [](x = 1))
====
",
        "SPECIFICATION Spec\nPROPERTY Stays\n",
        "\
State 1: <Initial predicate>
x = 0

State 2: <Up line 5, col 7 to line 5, col 25 of module M>
x = 1

State 3: <Up line 5, col 7 to line 5, col 25 of module M>
x = 2
",
    );
}
