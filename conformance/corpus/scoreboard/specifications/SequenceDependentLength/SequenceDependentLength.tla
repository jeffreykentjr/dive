---- MODULE SequenceDependentLength ----
EXTENDS Naturals, Sequences
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Len(Append([i \in 1..x |-> i], 1))
Inv == x # 2
====
