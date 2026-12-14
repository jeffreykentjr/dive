---- MODULE Unsup ----
\* A temporal property with PrintT in Next: refused by the core before the search.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3 /\ PrintT(x)
Live == <>(x = 2)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
====
