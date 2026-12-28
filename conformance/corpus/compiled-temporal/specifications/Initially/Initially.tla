---- MODULE Initially ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..2
Init == x \in {0, 1}
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Small == x < 2 /\ [][x' # x]_x
Zero == x = 0 /\ [][x' # x]_x
====
