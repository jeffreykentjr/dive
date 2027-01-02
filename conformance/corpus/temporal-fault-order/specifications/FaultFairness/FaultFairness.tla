---- MODULE FaultFairness ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in {(x + 1) % 4, 0}
Spec == Init /\ [][Next]_x /\ SF_x(x' # x /\ Next)
P == []<>(x = 0)
V == [][x' > x]_x
====
