---- MODULE IsFiniteModelValue ----
EXTENDS Integers, FiniteSets
CONSTANT m
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == IsFiniteSet(IF x = 0 THEN m ELSE x)
====
