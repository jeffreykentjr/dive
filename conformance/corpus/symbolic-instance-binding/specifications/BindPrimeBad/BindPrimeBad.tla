---- MODULE BindPrimeBad ----
EXTENDS Integers
VARIABLE pc
Procs == {1, 2}
Phase(p) == IF pc[p] \in {1, 2} THEN "busy" ELSE "idle"
Init == pc = [p \in Procs |-> 0]
Step(p) == pc' = [pc EXCEPT ![p] = (@ + 1) % 3]
Next == \E p \in Procs : Step(p)
Spec == Init /\ [][Next]_pc
TypeOK == pc \in [Procs -> 0..2]
A == INSTANCE AbsPhase WITH phase <- [p \in Procs |-> IF pc[p] = 2 THEN "idle" ELSE Phase(p)],
                            ready <- {p \in Procs : pc[p] = 2}
Refines == A!ASpec
====
