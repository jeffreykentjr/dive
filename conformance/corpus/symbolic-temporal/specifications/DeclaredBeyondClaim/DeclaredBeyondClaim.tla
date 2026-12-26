---- MODULE DeclaredBeyondClaim ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x = 2 /\ x' = 1
Grow == x' = x + 1
TypeInvariant == x \in 0..1
Spec == Init /\ [][Next]_x
Prop == WF_x(Grow)
====
