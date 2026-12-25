---- MODULE OverrideNat ----
EXTENDS Naturals
VARIABLE x
Init == x \in Nat
Next == UNCHANGED x
Inv == x < 2
====
