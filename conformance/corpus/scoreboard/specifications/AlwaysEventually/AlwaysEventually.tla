---- MODULE AlwaysEventually ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x # 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <>[](x = 3) /\ []<>(x = 3)
====
