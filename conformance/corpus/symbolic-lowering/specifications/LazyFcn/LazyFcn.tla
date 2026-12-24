---- MODULE LazyFcn ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 9 /\ ([i \in 0..1 |-> 1 \div i][1] = 1)
====
