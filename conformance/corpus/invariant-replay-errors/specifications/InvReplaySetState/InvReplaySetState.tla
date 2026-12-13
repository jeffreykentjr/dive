---- MODULE InvReplaySetState ----
EXTENDS Naturals
VARIABLES a, b, c, x, s
Init == a = 0 /\ b = 0 /\ c = 0 /\ x = 0 /\ s = {0}
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED s
           /\ \/ a' = (a + 1) % 4 /\ UNCHANGED <<b, c>>
              \/ b' = (b + 1) % 4 /\ UNCHANGED <<a, c>>
              \/ c' = (c + 1) % 4 /\ UNCHANGED <<a, b>>
Inv == x < 3 \/ a # 2 \/ <<a, b, c>>[9] \in s
====
