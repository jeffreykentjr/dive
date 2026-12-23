---- MODULE ExceptAtVariable ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES x, f
Perms == Permutations(P)
TypeOK == x \in P /\ f \in [P -> 0..2]
Init == x \in P /\ f \in [P -> 0..2]
Next == f' = [f EXCEPT ![x] = 2] /\ UNCHANGED x
====
