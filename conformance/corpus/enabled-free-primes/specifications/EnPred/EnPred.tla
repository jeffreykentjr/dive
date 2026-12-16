---- MODULE EnPred ----
EXTENDS Integers
VARIABLES x, h, g
vars == <<x, h, g>>
Init == x = 0 /\ h = 0 /\ g = 0
Next == x' = 1 - x /\ h' = (h + 1) % 3 /\ g' = g
B == x = 1 /\ x' = 0 /\ h = 2
Spec == Init /\ [][Next]_vars
PD == [](~ENABLED <<B>>_g)
====
