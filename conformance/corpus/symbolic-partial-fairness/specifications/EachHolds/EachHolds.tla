---- MODULE EachHolds ----
EXTENDS Integers
VARIABLES n, m
vars == <<n, m>>
Procs == {1, 2}
Init == n = [p \in Procs |-> 0] /\ m = 0
TypeOK == n \in [Procs -> 0..1] /\ m \in 0..1
Set(p) == n[p] = 0 /\ n' = [n EXCEPT ![p] = 1]
Flip == m' = 1 - m
Next == Flip /\ ((\E p \in Procs : Set(p)) \/ n' = n)
Spec == Init /\ [][Next]_vars /\ \A p \in Procs : WF_n(Set(p))
Claim == <>(\A p \in Procs : n[p] = 1)
====
