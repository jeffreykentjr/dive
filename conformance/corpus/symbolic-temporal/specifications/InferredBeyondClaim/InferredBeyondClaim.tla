---- MODULE InferredBeyondClaim ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x = 2 /\ x' = 1
Grow == x' = x + 1
Spec == Init /\ [][Next]_x
Prop == WF_x(Grow)
====
