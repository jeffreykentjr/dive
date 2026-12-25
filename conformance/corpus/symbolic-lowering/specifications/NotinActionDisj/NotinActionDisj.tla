---- MODULE NotinActionDisj ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ ~(~TRUE /\ ~TRUE)
Inv == x < 9
====
