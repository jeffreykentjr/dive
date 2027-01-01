---- MODULE OwnHolds ----
EXTENDS Integers
VARIABLES n, turn, seen
vars == <<n, turn, seen>>
S == INSTANCE Sched
Init == S!Init /\ seen = 0
TypeOK == n \in 0..3 /\ turn \in 0..1 /\ seen \in 0..1
Take(k) == S!Take(k) /\ seen' = k
Reset == S!Reset /\ UNCHANGED seen
Next == (\E k \in 0..1 : Take(k)) \/ Reset
Spec == Init /\ [][Next]_vars /\ (\A k \in 0..1 : WF_vars(Take(k))) /\ WF_vars(Reset)
Claim == S!Spec
====
