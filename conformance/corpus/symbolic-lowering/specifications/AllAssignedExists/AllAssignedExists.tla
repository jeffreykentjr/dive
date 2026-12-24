---- MODULE AllAssignedExists ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' \in {0, 1} /\ \E i \in {1, 2} : i > 0 /\ x' < i
Inv == x < 9
====
