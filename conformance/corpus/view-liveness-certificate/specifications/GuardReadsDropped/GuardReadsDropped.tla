---- MODULE GuardReadsDropped ----
\* Action guards read c, which DropC drops, and choose the successor's class:
\* from x = 0, c = 0 leads to x = 1 and c = 1 leads to x = 2. The state with
\* x = 0 and c = 1 falls in the initial class, so TLC sees only the cycle
\* between x = 0 and x = 1 and reports a violation the full graph does not have.
EXTENDS Naturals
VARIABLES x, c, z, w
vars == <<x, c, z, w>>
Init == x = 0 /\ c = 0 /\ z = 0 /\ w = 0
A == x = 0 /\ c = 0 /\ x' = 1 /\ c' = 0 /\ z' = 1 - z /\ w' = 1 - w
B == x = 1 /\ x' = 0 /\ c' = 1 /\ z' = 1 - z /\ w' = 1 - w
D == x = 0 /\ c = 1 /\ x' = 2 /\ c' = 1 /\ z' = 1 - z /\ w' = 1 - w
Done == x = 2 /\ UNCHANGED vars
Next == A \/ B \/ D \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Prop == <>(x = 2)
DropC == <<x, z>>
DropW == <<x, c, z>>
====
