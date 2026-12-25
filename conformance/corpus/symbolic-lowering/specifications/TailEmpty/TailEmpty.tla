---- MODULE TailEmpty ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (Len(Tail(<<>>)) = x) /\ x < 2 /\ x' = x + 1
Inv == x < 9
====
