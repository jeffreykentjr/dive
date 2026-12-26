---- MODULE ConstViolatedTwin ----
\* ConstViolated with its open constants as variables that no step changes.
EXTENDS Naturals, FiniteSets
CONSTANT Limit
VARIABLES N, Values, x, seen

Init == /\ N \in 1..Limit
        /\ Values \in SUBSET {"a", "b"}
        /\ Values # {}
        \* Not a disjunction: TLC would generate a state once for each arm.
        /\ IF N = 2 THEN "a" \in Values ELSE TRUE
        /\ x = 0
        /\ seen \in Values
Step == /\ x < N
        /\ x' = x + 1
        /\ seen' \in Values
        /\ UNCHANGED <<N, Values>>
Done == /\ x = N
        /\ UNCHANGED <<N, Values, x, seen>>
Next == Step \/ Done
TypeOK == /\ x \in 0..3
          /\ seen \in {"a", "b"}
Bounded == x < 3
====
