---- MODULE InferredBeyondRefinement ----
EXTENDS Integers
VARIABLE x
A == INSTANCE InferredBeyondAbstract WITH v <- x
Init == x = 2
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == A!Claim
====
