---- MODULE LetConstantAction ----
\* A constant definition used as an action through a `LET` definition: TLC
\* reads its start-up value, so it generates one successor, not one for each
\* disjunct (issue #2263). `Unfolded` is the control, which TLC does split.
EXTENDS Naturals
VARIABLE x

G == TRUE \/ TRUE
E == \E k \in {1, 2} : TRUE
H == LET m == G IN m

Init == x = 0
Step == x < 2 /\ x' = x + 1

Direct == G /\ Step
Named == (LET m == G IN m) /\ Step
Chained == (LET m == G
                n == m
            IN n) /\ Step
Exists == (LET m == E IN m) /\ Step
LetOne == (LET m == 1 IN G) /\ Step
Parameter == (LET m(a) == G IN m(1)) /\ Step
Wrapped == H /\ Step
Unfolded == (LET m == TRUE \/ TRUE IN m) /\ Step
====
