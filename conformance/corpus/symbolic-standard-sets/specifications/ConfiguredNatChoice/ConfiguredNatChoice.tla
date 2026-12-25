---- MODULE ConfiguredNatChoice ----
\* A step chooses from the configured `Nat` and reaches 3, which `Inv` excludes.
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..5
Init == x = 0
Next == \E y \in Nat : y = x + 1 /\ x' = y
Inv == x < 3
====
