---- MODULE ScopedStandardValueInBase ----
\* A value for `Nat` scoped to the module that uses it is ignored too.
EXTENDS StandardBase
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 16 /\ x' \in Use
====
