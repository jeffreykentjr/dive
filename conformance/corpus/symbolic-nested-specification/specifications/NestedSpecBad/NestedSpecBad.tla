---- MODULE NestedSpecBad ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
TypeOK == x \in 0..3
Small == x < 3
Box == [][Next]_x
Inner == Init /\ [][Next]_x
Spec == Inner /\ WF_x(Next)
====
