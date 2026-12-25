---- MODULE ParamAction ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
P(A) == A /\ x < 2 /\ x' = x + 1
Next == P(\/ TRUE \/ x = 0)
Inv == x < 9
====
