---- MODULE DomainEmptyFault ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == \A i \in 1..(x - x) : 1 \div 0 = 1
====
