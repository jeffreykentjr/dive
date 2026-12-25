---- MODULE ForallStateSet ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ (\A i \in {0, 1, 2} \ {x} : i > x \/ i < 2) /\ x' = x + 1
Inv == x < 9
====
