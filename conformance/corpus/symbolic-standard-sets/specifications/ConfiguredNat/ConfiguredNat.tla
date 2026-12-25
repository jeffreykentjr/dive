---- MODULE ConfiguredNat ----
\* A value for `Nat` is the set the specification reads: `x` leaves it at 3
\* and starts again.
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..5
Init == x = 0
Next == x' = IF x \in Nat THEN x + 1 ELSE 0
Inv == x <= 3
====
