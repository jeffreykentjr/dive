---- MODULE Search ----
EXTENDS Graph
VARIABLES at, pc
Init == at = 0 /\ pc = "run"
Go == pc = "run" /\ at # Last /\ at' = Succ[at] /\ UNCHANGED pc
End == pc = "run" /\ at = Last /\ pc' = "done" /\ UNCHANGED at
Spec == Init /\ [][Go \/ End]_<<at, pc>> /\ WF_<<at, pc>>(Go \/ End)
====
