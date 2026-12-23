---- MODULE UnboundedSelfReference ----
EXTENDS Naturals
VARIABLE x
Op == 1
B == Op + 1
Init == x = 0
Next == x < Op /\ x' = x + 1
====
