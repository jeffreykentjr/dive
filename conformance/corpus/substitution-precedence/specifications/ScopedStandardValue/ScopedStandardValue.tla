---- MODULE ScopedStandardValue ----
\* TLC ignores a module-scoped value on an operator it implements in Java,
\* so `Nat` stays the natural numbers and `x` passes 3.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 9 /\ x' = x + 1 /\ x' \in Nat
Inv == x < 9
====
