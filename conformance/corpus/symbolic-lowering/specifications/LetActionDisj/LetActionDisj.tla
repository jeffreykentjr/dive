---- MODULE LetActionDisj ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ LET A == \/ TRUE \/ TRUE IN A
Inv == x < 9
====
