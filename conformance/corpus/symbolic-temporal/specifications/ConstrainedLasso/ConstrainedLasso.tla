---- MODULE ConstrainedLasso ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..5
Init == x = 0
Next == \/ x < 3 /\ x' = x + 1
        \/ x = 3 /\ x' = 1
        \/ x = 2 /\ x' = 4
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Escapes == <>(x = 4)
Returns == []<>(x = 0)
Low == x <= 3
====
