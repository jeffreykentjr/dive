---- MODULE DisabledAngleBad ----
EXTENDS Integers
VARIABLES x
TypeInvariant == x \in 0..5
Init == x = 0
Next == x < 5 /\ x' = x + 1
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(~ENABLED <<Next>>_x /\ x = 0)
====
