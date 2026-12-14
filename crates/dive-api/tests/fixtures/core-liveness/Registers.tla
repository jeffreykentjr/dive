---- MODULE Registers ----
\* TLCSet with a temporal property: refused by the core.
EXTENDS Naturals, TLC
VARIABLES x
Init == x = 0
Next == x' = (x + 1) % 3 /\ TLCSet(1, x)
P == []<>(x = 0)
====
