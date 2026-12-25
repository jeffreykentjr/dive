---- MODULE NamedBoxBad ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
TypeOK == x \in 0..3
Small == x < 3
Box == [][Next]_x
Spec == Init /\ Box
====
