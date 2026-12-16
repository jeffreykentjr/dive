---- MODULE EnInv ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\ h = 0
Next == x' = 1 - x /\ h' = (h + 1) % 3
B == x = 1 /\ x' = 0
InvMod == x = 0 \/ ENABLED <<B>>_<<h % 1>>
InvPend == x = 0 \/ ENABLED (<<B>>_h /\ h' = h)
ActC == ENABLED <<B>>_h \/ x = 0
====
