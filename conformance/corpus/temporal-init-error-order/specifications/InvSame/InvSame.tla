---- MODULE InvSame ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x # 0
Live == <>(1 \div x = 1)
Spec == Init /\ [][Next]_x
====
