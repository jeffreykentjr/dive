---- MODULE Constrained ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..5
Init == x = 0
Next == \/ x < 3 /\ x' = x + 1
        \/ x = 3 /\ x' \in {1, 4}
        \/ x = 4 /\ x' = 5
        \/ x = 5 /\ x' = 4
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Low == x <= 3
Returns == []<>(x = 1)
Escapes == <>(x = 4)
====
