---- MODULE InferredLoop ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Small == x < 100
Next == x' = IF x < 3 THEN x + 1 ELSE 1
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(x = 1) /\ []<>(x = 3)
====
