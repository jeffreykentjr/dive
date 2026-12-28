---- MODULE Steps ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..4
Init == x = 0
Next == \/ x < 4 /\ x' = x + 1
        \/ x > 2 /\ x' = 0
        \/ x = 3 /\ x' = 1
Spec == Init /\ [][Next]_x
Moves == [][x' = x + 1 \/ x' \in {0, 1}]_x
Resets == [][x' = x + 1 \/ x' = 0]_x
====
