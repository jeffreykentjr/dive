---- MODULE NestedSpec ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
TypeOK == x \in 0..3
Small == x < 3
Box == [][Next]_x
Inner == Init /\ Box
Spec == Inner /\ WF_x(Next)
====
