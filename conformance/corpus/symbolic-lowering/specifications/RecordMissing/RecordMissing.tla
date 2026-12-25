---- MODULE RecordMissing ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
R == [a |-> 1]
Inv == x < 1 \/ R.a = x
====
