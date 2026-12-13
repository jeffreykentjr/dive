---- MODULE FcnStateIndex ----
\* An invariant applies a function-valued state variable outside its domain (#1769).
EXTENDS Naturals
VARIABLES x, f
TypeInvariant == x \in 0..3 /\ f \in [0..1 -> 0..1]
Init == x = 0 /\ f = [i \in 0..1 |-> 0]
Next == x' = (x + 1) % 4 /\ UNCHANGED f
Small == f[x] = 0
====
