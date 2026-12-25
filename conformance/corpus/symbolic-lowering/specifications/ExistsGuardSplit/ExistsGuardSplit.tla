---- MODULE ExistsGuardSplit ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ \E i \in {1,2} : i > 0
Inv == x < 9
====
