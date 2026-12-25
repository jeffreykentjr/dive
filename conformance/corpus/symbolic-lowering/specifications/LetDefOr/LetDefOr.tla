---- MODULE LetDefOr ----
\* A disjunction in a LET definition used as an action splits the step.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == LET A == x = 0 \/ x >= 0
        IN x < 2 /\ A /\ x' = x + 1
Stop == x = 2 /\ x' = x
Next == Step \/ Stop
====
