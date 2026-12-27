---- MODULE Recurs ----
EXTENDS Integers
\* Leave is enabled at every other step only, which weak fairness never
\* forces and strong fairness does.
VARIABLES x, done
vars == <<x, done>>
Init == x = 0 /\ done = FALSE
Flip == x' = 1 - x /\ UNCHANGED done
Leave == x = 1 /\ done' = ~done /\ x' = 0
Next == Flip \/ Leave
Strong == Init /\ [][Next]_vars /\ WF_vars(Flip) /\ SF_vars(Leave)
Weak == Init /\ [][Next]_vars /\ WF_vars(Flip) /\ WF_vars(Leave)
Again == []<>done
====
