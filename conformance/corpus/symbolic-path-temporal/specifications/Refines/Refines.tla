---- MODULE Refines ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == x' = 1 - x /\ UNCHANGED y
Other == y' = 1 - y /\ UNCHANGED x
Spec == Init /\ [][Step \/ Other]_vars /\ WF_vars(Step)
Partial == Init /\ [][Step \/ Other]_vars /\ WF_vars(Other)
A == INSTANCE RefinesAbs WITH v <- x, w <- y
Claim == A!Spec
====
