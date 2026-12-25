---- MODULE CaseActionDisj ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ CASE x = 0 -> (TRUE \/ TRUE) [] OTHER -> TRUE
Inv == x < 9
====
