---- MODULE InferredEnabled ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Small == x < 100
Next == x < 5 /\ x' = x + 1
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(ENABLED <<Next>>_x)
====
