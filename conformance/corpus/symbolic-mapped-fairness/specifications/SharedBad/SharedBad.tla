---- MODULE SharedBad ----
EXTENDS Graph
VARIABLES at, pc
vars == <<at, pc>>
Next3 == [n \in Nodes |-> IF n < 3 THEN n + 1 ELSE n]
A == INSTANCE Search WITH pc <- IF pc = 2 THEN "done" ELSE "run"
Init == at = 0 /\ pc = 0
TypeOK == at \in 0..3 /\ pc \in 0..2
Go == pc = 0 /\ at # Last /\ at' = Succ[at] /\ UNCHANGED pc
End == pc < 2 /\ at = Last /\ pc' = pc + 1 /\ UNCHANGED at
Spec == Init /\ [][Go \/ End]_vars /\ WF_vars(Go) /\ WF_vars(pc = 0 /\ End)
Claim == A!Spec
====
