---- MODULE ModNegative ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == 5 % (x - 3) >= 0
====
