---- MODULE HeadEmpty ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (Head(<<>>) = 1) /\ x < 2 /\ x' = x + 1
Inv == x < 9
====
