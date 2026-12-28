---- MODULE Counter ----
EXTENDS Integers
CONSTANT Limit
VARIABLE n
Init == n = 0
Next == n < Limit /\ n' = n + 1
Spec == Init /\ [][Next]_n /\ WF_n(Next)
====
