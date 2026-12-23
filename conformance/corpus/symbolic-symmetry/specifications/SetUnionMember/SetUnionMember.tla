---- MODULE SetUnionMember ----
EXTENDS TLC
CONSTANT P
VARIABLES x, y
Perms == Permutations(P)
Fam == {{p} : p \in P}
TypeOK == x \in SUBSET Fam /\ y \in Fam
Init == x = {} /\ y \in Fam
Next == x' = x \cup {y} /\ UNCHANGED y
====
