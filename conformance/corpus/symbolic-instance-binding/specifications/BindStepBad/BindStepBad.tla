---- MODULE BindStepBad ----
EXTENDS Integers
VARIABLE pc
Procs == {1, 2}
Phase(p) == IF pc[p] \in {1, 2} THEN "busy" ELSE "idle"
Init == pc = [p \in Procs |-> 0]
Step(p) == pc' = [pc EXCEPT ![p] = (@ + 1) % 3]
Next == \/ \E p \in Procs : Step(p)
        \/ pc = [p \in Procs |-> 0] /\ pc' = [p \in Procs |-> 1]
Spec == Init /\ [][Next]_pc
TypeOK == pc \in [Procs -> 0..2]
A == INSTANCE AbsPhase WITH phase <- [p \in Procs |-> Phase(p)],
                            ready <- {p \in Procs : pc[p] = 2}
Refines == A!ASpec
====
