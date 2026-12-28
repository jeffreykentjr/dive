---- MODULE Refused ----
EXTENDS Integers, Sequences, TLC
CONSTANT Procs
VARIABLES done, n
vars == <<done, n>>
TypeInvariant == done \in [Procs -> BOOLEAN] /\ n \in 0..3
Init == done = [p \in Procs |-> FALSE] /\ n = 0
Step(p) == ~done[p] /\ done' = [done EXCEPT ![p] = TRUE] /\ n' = n + 1
Next == \E p \in Procs : Step(p)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Every == <>(\A p \in Procs : done[p])
Symmetric == Permutations(Procs)
Rises == n' > n
Counted == n
Grows == WF_n(n < 2 /\ n' = n + 1)
====
