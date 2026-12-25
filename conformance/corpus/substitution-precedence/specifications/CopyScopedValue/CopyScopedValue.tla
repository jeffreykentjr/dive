---- MODULE CopyScopedValue ----
EXTENDS Naturals, FiniteSets, ValueBase
VARIABLE x
Init == x \in 1..(10 * Cardinality({v \in 0..4 : v \in Nat}) + Used)
Next == UNCHANGED x
====
