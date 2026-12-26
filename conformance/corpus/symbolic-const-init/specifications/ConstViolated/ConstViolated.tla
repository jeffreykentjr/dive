---- MODULE ConstViolated ----
EXTENDS Naturals, FiniteSets
CONSTANTS N, Values, Limit
VARIABLES x, seen

ConstInit == /\ N \in 1..Limit
             /\ Values \in SUBSET {"a", "b"}
             /\ Values # {}

ASSUME N # 2 \/ "a" \in Values

Init == /\ x = 0
        /\ seen \in Values
Step == /\ x < N
        /\ x' = x + 1
        /\ seen' \in Values
Done == /\ x = N
        /\ UNCHANGED <<x, seen>>
Next == Step \/ Done
TypeOK == /\ x \in 0..3
          /\ seen \in {"a", "b"}
Bounded == x < 3
====
