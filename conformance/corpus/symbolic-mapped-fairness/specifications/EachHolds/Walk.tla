---- MODULE Walk ----
EXTENDS Integers
CONSTANT Procs
VARIABLES pos, pc
vars == <<pos, pc>>
Init == pos = [p \in Procs |-> 0] /\ pc = "run"
Move(p) == pc = "run" /\ pos[p] = 0 /\ pos' = [pos EXCEPT ![p] = 1] /\ UNCHANGED pc
Stop == pc = "run" /\ (\A p \in Procs : pos[p] = 1) /\ pc' = "stop" /\ UNCHANGED pos
Next == (\E p \in Procs : Move(p)) \/ Stop
Spec == Init /\ [][Next]_vars /\ (\A p \in Procs : WF_vars(Move(p))) /\ WF_vars(Stop)
====
