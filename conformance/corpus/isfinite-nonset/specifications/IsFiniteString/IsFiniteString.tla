---- MODULE IsFiniteString ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
\* Evaluated first on the successor, where TLC names the error's class.
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ IsFiniteSet(IF x = 1 THEN "a" ELSE "b")
====
