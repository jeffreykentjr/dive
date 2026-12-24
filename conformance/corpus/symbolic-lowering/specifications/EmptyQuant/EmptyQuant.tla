---- MODULE EmptyQuant ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 9 /\ ((\A i \in {} : 1 \div 0 = 1) /\ ~(\E i \in {} : TRUE))
====
