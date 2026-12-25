---- MODULE MultiBoundAction ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == \/ \E a \in {}, b \in {1 \div x} : x' = a
        \/ x < 2 /\ x' = x + 1
Inv == x < 9
====
