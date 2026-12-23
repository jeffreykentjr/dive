---- MODULE SetKeyDomain ----
EXTENDS TLC
CONSTANT S
VARIABLE x
T == {{s} : s \in S}
TypeOK == x \in [T -> BOOLEAN]
Init == x = [t \in T |-> FALSE]
Next == \E s \in S : x' = [x EXCEPT ![{s}] = TRUE]
Sym == Permutations(S)
====
