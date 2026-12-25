---- MODULE CaseSplits ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ (CASE x = 0 -> (TRUE \/ TRUE) [] OTHER -> TRUE) /\ x' = x + 1
Inv == x < 9
====
