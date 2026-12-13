---- MODULE CounterSomeMembers ----
\* The dropped counter c decides when x becomes 1, so in the initial DropC
\* class <>(x = 1) is one step away for the member with c = 2 and further
\* for the others. TLC keeps c = 0, merges the state with c = 2 into the
\* initial class, and reports a violation the full graph does not have.
EXTENDS Naturals
VARIABLES x, c, z, w
vars == <<x, c, z, w>>
Init == x = 0 /\ c = 0 /\ z = 0 /\ w = 0
Next == /\ x' = (IF c = 2 THEN 1 ELSE x)
        /\ c' = (c + 1) % 3
        /\ z' = 1 - z /\ w' = 1 - w
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Prop == <>(x = 1)
DropC == <<x, z>>
DropW == <<x, c, z>>
====
