---- MODULE AssumeQuant ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
ASSUME \A k \in {1} : LET j == k IN j = 2
Init == x = 0
Next == x' = x
Inv == x = 0
====
