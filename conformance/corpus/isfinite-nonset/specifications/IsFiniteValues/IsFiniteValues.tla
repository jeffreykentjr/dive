---- MODULE IsFiniteValues ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ IsFiniteSet(<<x>>)
       /\ IsFiniteSet([a |-> x])
       /\ IsFiniteSet([i \in {1, 2} |-> x])
       /\ IsFiniteSet({x})
====
