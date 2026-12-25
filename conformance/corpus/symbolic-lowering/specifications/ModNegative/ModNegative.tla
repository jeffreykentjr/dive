---- MODULE ModNegative ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (5 % (x - 3) >= 0) /\ x < 2 /\ x' = x + 1
Inv == x < 9
====
