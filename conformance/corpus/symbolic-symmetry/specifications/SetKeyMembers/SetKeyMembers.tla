---- MODULE SetKeyMembers ----
EXTENDS TLC
CONSTANT S
VARIABLE x
T == {{s} : s \in S}
TypeOK == x \subseteq T
Init == x = {}
Next == \E s \in S : x' = x \cup {{s}}
Sym == Permutations(S)
====
