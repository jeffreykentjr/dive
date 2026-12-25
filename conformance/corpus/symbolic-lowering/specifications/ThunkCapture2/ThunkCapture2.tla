---- MODULE ThunkCapture2 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
F(v) == {v + i : i \in {10}}
Inv == UNION {F(i) : i \in {x}} = {x + 10}
====
