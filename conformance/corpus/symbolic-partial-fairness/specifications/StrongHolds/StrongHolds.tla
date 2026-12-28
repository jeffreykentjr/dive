---- MODULE StrongHolds ----
EXTENDS Integers
VARIABLES n, m
vars == <<n, m>>
Init == n = 0 /\ m = 0
TypeOK == n \in 0..2 /\ m \in 0..1
Bump == n < 2 /\ n' = n + 1
Open == m = 1 /\ Bump
Wrap == n = 2 /\ n' = 0
Flip == m' = 1 - m
Next == Flip /\ (Open \/ n' = n)
Spec == Init /\ [][Next]_vars /\ WF_m(Flip) /\ SF_n(Open)
Claim == <>(n = 2)
====
