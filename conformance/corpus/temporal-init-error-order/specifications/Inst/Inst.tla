---- MODULE Inst ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == FALSE /\ x' = x
I == INSTANCE InstInner WITH y <- x
Live == I!Ev
Spec == Init /\ [][Next]_x
====
