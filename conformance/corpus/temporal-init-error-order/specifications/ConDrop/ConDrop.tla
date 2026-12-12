---- MODULE ConDrop ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Con == x # 0
Live == <>(1 \div x = 1)
Spec == Init /\ [][Next]_x
====
