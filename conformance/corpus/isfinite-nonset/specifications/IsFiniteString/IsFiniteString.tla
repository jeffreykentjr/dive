---- MODULE IsFiniteString ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == IsFiniteSet(IF x = 0 THEN "a" ELSE "b")
====
