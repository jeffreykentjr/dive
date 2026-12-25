---- MODULE ScopedSetSubstitution ----
EXTENDS Naturals, FiniteSets, ScopedBase
VARIABLE x
Init == x = 0
Next == x' = (x + Cardinality(Nat) + 3 * F) % 16
====
