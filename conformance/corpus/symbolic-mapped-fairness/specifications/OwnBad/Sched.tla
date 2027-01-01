---- MODULE Sched ----
EXTENDS Integers
VARIABLES n, turn
vars == <<n, turn>>
Init == n = 0 /\ turn = 0
Take(k) == turn = k /\ n < 3 /\ n' = n + 1 /\ turn' = 1 - turn
Reset == n = 3 /\ n' = 0 /\ UNCHANGED turn
Spec == Init /\ [][(\E k \in 0..1 : Take(k)) \/ Reset]_vars
        /\ (\A k \in 0..1 : WF_vars(Take(k))) /\ WF_vars(Reset)
====
