---- MODULE ChooseNone ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == (CHOOSE i \in {1} : i > x) = 1
====
