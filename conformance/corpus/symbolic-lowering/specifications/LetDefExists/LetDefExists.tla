---- MODULE LetDefExists ----
\* An existential in a LET definition used as an action splits the step.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == LET E == \E i \in {1, 2} : i > x
        IN E /\ x' = x + 1
Stop == x = 2 /\ x' = x
Next == Step \/ Stop
====
