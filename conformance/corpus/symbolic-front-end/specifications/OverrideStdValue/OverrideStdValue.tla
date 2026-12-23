---- MODULE OverrideStdValue ----
EXTENDS Naturals, FiniteSets, Base
B == {0, 1, 2}
VARIABLE x
TypeOK == x \in 0..20
Init == x = 0
Next == x < Cardinality(Nat) + 4 * Use /\ x' = x + 1
====
