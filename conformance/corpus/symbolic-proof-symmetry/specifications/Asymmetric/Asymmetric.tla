---- MODULE Asymmetric ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f
TypeOK == f \in [P -> 0..2]
Init == f = [p \in P |-> 0]
Next == \E p \in P : f[p] < 2 /\ f' = [f EXCEPT ![p] = @ + 1]
IA == f # [p \in P |-> IF p = (CHOOSE x \in P : TRUE) THEN 0 ELSE 1]
Sym == Permutations(P)
====
