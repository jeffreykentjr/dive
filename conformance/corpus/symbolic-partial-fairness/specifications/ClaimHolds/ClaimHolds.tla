---- MODULE ClaimHolds ----
EXTENDS Integers
VARIABLES n, m
vars == <<n, m>>
Init == n = 0 /\ m = 0
TypeOK == n \in 0..2 /\ m \in 0..1
Bump == n < 2 /\ n' = n + 1
Open == m = 1 /\ Bump
Wrap == n = 2 /\ n' = 0
Flip == m' = 1 - m
Next == Flip /\ (Bump \/ Wrap)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Claim == WF_n(Bump) /\ SF_m(Flip)
====
