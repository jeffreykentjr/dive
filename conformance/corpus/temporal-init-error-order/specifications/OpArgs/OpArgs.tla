---- MODULE OpArgs ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == FALSE /\ x' = x
Ev(v) == <>(1 \div v = 1)
Live == Ev(x)
Spec == Init /\ [][Next]_x
====
