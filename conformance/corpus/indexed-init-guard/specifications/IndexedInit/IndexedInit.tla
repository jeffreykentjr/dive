---- MODULE IndexedInit ----
EXTENDS Naturals
VARIABLE x
CONSTANT g
f == [i \in {1} |-> TRUE \/ TRUE]
TypeInvariant == x \in 0..2
Init == g[1] /\ x = 0
Next == /\ g[1]
        /\ x < 2
        /\ x' = x + 1
====
