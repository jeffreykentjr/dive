---- MODULE MultiBoundMap ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == ({a : a \in {}, b \in {1 \div x}} = {}) /\ x < 2 /\ x' = x + 1
Inv == x < 9
====
