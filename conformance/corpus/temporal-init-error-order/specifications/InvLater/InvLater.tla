---- MODULE InvLater ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == x # 1
Live == <>(x = 0 => 1 \div x = 0)
Spec == Init /\ [][Next]_x
====
