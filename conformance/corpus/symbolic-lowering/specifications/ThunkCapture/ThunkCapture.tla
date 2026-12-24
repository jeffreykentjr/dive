---- MODULE ThunkCapture ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
F(v) == \A i \in {5} : v < 5
Inv == \A i \in {x} : F(i)
====
