---- MODULE UnchangedAssigned ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' \in {0, 1} /\ UNCHANGED x
Inv == x = 0
====
