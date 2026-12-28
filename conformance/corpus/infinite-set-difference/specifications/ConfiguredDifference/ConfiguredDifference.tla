---- MODULE ConfiguredDifference ----
EXTENDS Naturals

\* The configuration sets the constant C to a difference of an infinite set.

CONSTANTS Low, C
VARIABLE x

Positive == Nat \ {0}

Init == x = 3
Next == x > Low /\ x' = x - 1

InConfigured == [a |-> x] \in [a : C]
====
