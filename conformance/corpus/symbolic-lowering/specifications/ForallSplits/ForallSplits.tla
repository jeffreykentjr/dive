---- MODULE ForallSplits ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ (\A i \in {1, 2} : i > 0 \/ x = 0) /\ x' = x + 1
Inv == x < 9
====
