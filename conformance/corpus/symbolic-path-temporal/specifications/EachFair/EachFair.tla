---- MODULE EachFair ----
EXTENDS Integers
VARIABLE done
Procs == {1, 2}
Init == done = [p \in Procs |-> FALSE]
Step(p) == ~done[p] /\ done' = [done EXCEPT ![p] = TRUE]
Next == \E p \in Procs : Step(p)
All == Init /\ [][Next]_done /\ \A p \in Procs : WF_done(Step(p))
One == Init /\ [][Next]_done /\ WF_done(Step(1))
First == <>done[1]
Second == <>done[2]
Every == \A p \in Procs : <>done[p]
====
