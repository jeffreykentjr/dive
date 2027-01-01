---- MODULE EachHolds ----
EXTENDS Integers
Procs == {1, 2}
VARIABLES pos, pc
vars == <<pos, pc>>
A == INSTANCE Walk WITH pos <- [p \in Procs |-> pos[p] \div 2],
                        pc <- IF \A p \in Procs : pc[p] = "stop" THEN "stop" ELSE "run"
Init == pos = [p \in Procs |-> 0] /\ pc = [p \in Procs |-> "run"]
TypeOK == pos \in [Procs -> 0..2] /\ pc \in [Procs -> {"run", "stop"}]
Move(p) == pos[p] < 2 /\ pos' = [pos EXCEPT ![p] = @ + 1] /\ UNCHANGED pc
Stop(p) == (\A q \in Procs : pos[q] = 2) /\ pc[p] = "run"
           /\ pc' = [pc EXCEPT ![p] = "stop"] /\ UNCHANGED pos
Next == \E p \in Procs : Move(p) \/ Stop(p)
Spec == Init /\ [][Next]_vars /\ (\A p \in Procs : WF_vars(Move(p))) /\ (\A p \in Procs : WF_vars(Stop(p)))
Claim == A!Spec
====
