---- MODULE NestedUnchanged ----
EXTENDS Naturals
CONSTANT K
VARIABLES n, a, b, c
pair == <<b, c>>
rest == <<a, pair>>
Init == n = 0 /\ a = 0 /\ b = 0 /\ c = 0
Next == \/ n < 3 /\ n' = n + 1 /\ UNCHANGED <<rest, c>>
        \/ n < 3 /\ n' = n + 1 /\ a' = 1 - a /\ UNCHANGED <<pair>>
        \/ n < 3 /\ n' = n + 1 /\ b' = 1 /\ UNCHANGED <<a, <<c>>>>
Bad == ~(a = 1 /\ b = 1)
Fine == c = 0 /\ n <= 3
====
