---- MODULE Except ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = [[i \in 0..3 |-> i] EXCEPT ![x] = @ + 1][x]
Inv == x # 2
====
