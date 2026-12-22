---- MODULE SetKeyLanes ----
EXTENDS TLC
CONSTANT S
VARIABLE f
T == {{s} : s \in S}
TypeOK == f \in [S -> SUBSET T]
Init == f = [s \in S |-> {}]
Next == \E s, t \in S : f' = [f EXCEPT ![s] = @ \cup {{t}}]
Sym == Permutations(S)
====
