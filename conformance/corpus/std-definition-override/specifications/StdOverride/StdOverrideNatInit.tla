---- MODULE StdOverrideNatInit ----
EXTENDS Naturals
VARIABLE x
Init == x \in Nat
Next == x' = x
Inv == x < 1
====
