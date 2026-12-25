---- MODULE ShortExists ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 9 /\ (\E i \in {1, 2} : i = 1 \/ 1 \div (i - 2) = 5)
====
