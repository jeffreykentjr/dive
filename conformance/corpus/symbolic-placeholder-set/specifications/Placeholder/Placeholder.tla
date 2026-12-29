---- MODULE Placeholder ----
\* A process holds a placeholder, then the set of those it still waits for.
EXTENDS Integers, FiniteSets
CONSTANT Unset
VARIABLES pc, temp
vars == <<pc, temp>>
Proc == 1..2
Init == pc = [p \in Proc |-> "start"] /\ temp = [p \in Proc |-> Unset]
Start(p) == /\ pc[p] = "start"
            /\ temp' = [temp EXCEPT ![p] = Proc \ {p}]
            /\ pc' = [pc EXCEPT ![p] = "wait"]
Wait(p) == /\ pc[p] = "wait"
           /\ IF temp[p] # {}
                 THEN /\ \E q \in temp[p] : temp' = [temp EXCEPT ![p] = temp[p] \ {q}]
                      /\ pc' = pc
                 ELSE /\ pc' = [pc EXCEPT ![p] = "done"]
                      /\ temp' = temp
Reset(p) == /\ pc[p] = "done"
            /\ temp' = [temp EXCEPT ![p] = Unset]
            /\ pc' = [pc EXCEPT ![p] = "start"]
Next == \E p \in Proc : Start(p) \/ Wait(p) \/ Reset(p)
\* Each `Start` step changes `temp` from the placeholder to a set.
Spec == /\ Init /\ [][Next]_vars
        /\ \A p \in Proc : WF_temp(Start(p)) /\ WF_vars(Wait(p))
Starts == \A p \in Proc : pc[p] = "start" ~> pc[p] = "wait"
Finishes == \A p \in Proc : pc[p] = "wait" ~> pc[p] = "done"
====
