---- MODULE AllAssignedUnchanged ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 0 /\ (UNCHANGED x \/ x' = 0)
Inv == x < 9
====
