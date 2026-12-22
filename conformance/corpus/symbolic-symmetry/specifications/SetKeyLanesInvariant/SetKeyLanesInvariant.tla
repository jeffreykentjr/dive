---- MODULE SetKeyLanesInvariant ----
EXTENDS TLC
CONSTANT S
VARIABLE f
T == {{s} : s \in S}
TypeOK == f \in [S -> SUBSET T]
Init == f = [s \in S |-> {}]
Next == \E s, t \in S : s # t /\ f' = [f EXCEPT ![s] = @ \cup {{t}}]
NoSelf == /\ TypeOK
          /\ \A p \in S : {p} \notin f[p]
Sym == Permutations(S)
====
