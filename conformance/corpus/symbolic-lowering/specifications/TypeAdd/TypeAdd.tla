---- MODULE TypeAdd ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (x + TRUE > 0) /\ x < 2 /\ x' = x + 1
Inv == x < 9
====
