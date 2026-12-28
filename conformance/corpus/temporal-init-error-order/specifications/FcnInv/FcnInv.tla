---- MODULE FcnInv ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == x # 1
Live == <>(x = 0 => [i \in {1} |-> i][x] = 1)
Spec == Init /\ [][Next]_x
====
