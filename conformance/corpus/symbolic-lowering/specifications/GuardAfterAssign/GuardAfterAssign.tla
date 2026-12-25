---- MODULE GuardAfterAssign ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' \in {0, 1, 2} /\ 1 \div x' = 1
Inv == x < 9
====
