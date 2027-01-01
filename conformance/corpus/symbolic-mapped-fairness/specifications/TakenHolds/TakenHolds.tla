---- MODULE TakenHolds ----
EXTENDS Integers
VARIABLES n, m
vars == <<n, m>>
A == INSTANCE Ring WITH h <- n \div 2
Init == n = 0 /\ m = 0
TypeOK == n \in 0..5 /\ m \in 0..1
Inc == n' = (n + 1) % 6 /\ UNCHANGED m
Back == n % 2 = 1 /\ n' = n - 1 /\ UNCHANGED m
Flip == m = 0 /\ m' = 1 /\ UNCHANGED n
Next == Inc \/ Back \/ Flip
Spec == Init /\ [][Next]_vars /\ WF_vars(Inc) /\ WF_vars(Flip)
Claim == A!Fair => <>(m = 1)
====
