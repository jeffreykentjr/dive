---- MODULE MultiBoundForall ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (\A a \in {}, b \in {1 \div x} : TRUE) /\ x < 2 /\ x' = x + 1
Inv == x < 9
====
