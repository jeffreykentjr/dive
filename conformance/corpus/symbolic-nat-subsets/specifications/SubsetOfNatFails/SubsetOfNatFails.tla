---- MODULE SubsetOfNatFails ----
\* `x - 2` is no natural number in the first state.
EXTENDS Integers, Sequences
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = (x + 1) % 4
Inv == {x, x - 2} \subseteq Nat
====
