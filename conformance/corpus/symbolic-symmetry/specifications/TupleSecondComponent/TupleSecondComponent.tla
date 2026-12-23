---- MODULE TupleSecondComponent ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE q
Perms == Permutations(P)
TypeOK == q \in P \X {1, 2}
Init == q \in P \X {1, 2}
Next == \E a \in P : q' = <<a, 3 - q[2]>>
====
