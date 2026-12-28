---- MODULE Quantified ----
EXTENDS Integers
CONSTANT Procs
VARIABLE done
TypeInvariant == done \in [Procs -> BOOLEAN]
Init == done = [p \in Procs |-> FALSE]
Step(p) == ~done[p] /\ done' = [done EXCEPT ![p] = TRUE]
Next == \E p \in Procs : Step(p)
All == Init /\ [][Next]_done /\ \A p \in Procs : WF_done(Step(p))
Some == Init /\ [][Next]_done /\ \A p \in Procs \ {CHOOSE q \in Procs : TRUE} : WF_done(Step(p))
Every == \A p \in Procs : <>done[p]
====
