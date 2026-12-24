---- MODULE InitConjunction ----
EXTENDS Naturals, TLC
VARIABLE x
TypeOK == x \in 0..5
Next == x' = IF x < 5 THEN x + 1 ELSE x
Init == x \in 0..3
Big == x > 1
Spec == 2 > 1 /\ Init /\ Big /\ [][Next]_x
====
