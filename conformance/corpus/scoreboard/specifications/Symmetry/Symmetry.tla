---- MODULE Symmetry ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Procs
VARIABLES x, s
TypeInvariant == x \in 0..3 /\ s \subseteq Procs
Init == x = 0 /\ s = {}
Next == x < 3 /\ x' = x + 1 /\ \E p \in Procs : s' = s \cup {p}
Inv == x # 2
Perms == Permutations(Procs)
====
