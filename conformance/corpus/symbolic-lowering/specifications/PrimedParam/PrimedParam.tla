---- MODULE PrimedParam ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Set(v) == x' = v
Inc(e) == e' = e + 1
Next == x < 2 /\ Inc(x)
Inv == x < 9
====
