---- MODULE InitAllAssigned ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1} /\ \E i \in {1, 2, 3} : i > x
Next == x' = x
Inv == x < 9
====
