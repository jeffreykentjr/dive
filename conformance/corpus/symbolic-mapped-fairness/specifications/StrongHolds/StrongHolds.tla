---- MODULE StrongHolds ----
EXTENDS Integers
VARIABLES n, m
vars == <<n, m>>
A == INSTANCE Count WITH n <- n \div 2
Init == n = 0 /\ m = 0
TypeOK == n \in 0..5 /\ m \in 0..1
Inc == n < 5 /\ n' = n + 1 /\ UNCHANGED m
Even == n \in {0, 2, 4} /\ Inc
Open == m = 1 /\ Inc
Flip == m' = 1 - m /\ UNCHANGED n
Next == Inc \/ Flip
Spec == Init /\ [][Next]_vars /\ WF_vars(Flip) /\ SF_vars(Open)
Claim == A!Strong
====
