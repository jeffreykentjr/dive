---- MODULE ValueBad ----
EXTENDS Integers, FiniteSets
VARIABLES a, b
vars == <<a, b>>
A == INSTANCE Cell WITH c <- a
B == INSTANCE Cell WITH c <- b
M == INSTANCE Cell WITH c <- 3 - a
Init == a = 0 /\ b = 0
TypeOK == a \in 0..3 /\ b \in 0..3
Left == A!Up /\ UNCHANGED b
Right == B!UpBy(1) /\ UNCHANGED a
Next == Left \/ Right
Spec == Init /\ [][Next]_vars
Claim == A!Deep(1) + B!Deep(1) # 2 * (a + b) + 6 \/ a + b < 4
====
