---- MODULE ConstantTrue ----
\* Constant invariants that are TRUE, beside one on the state.
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Inv == TRUE
Also == 1 = 1
Init == x = 0
Next == x' = 1 - x
====
