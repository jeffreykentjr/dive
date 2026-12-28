---- MODULE Stutters ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x = 1 /\ x' = 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Ends == <>[](x \in {2, 3})
Meets == <>(x = 2)
====
