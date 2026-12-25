---- MODULE AssumeLetTrue ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
ASSUME LET k == 2 IN k = 2
Init == x = 0
Next == x' = x
Inv == x = 0
====
