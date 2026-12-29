---- MODULE Members ----
\* PlusCal keeps the set of participants in a variable that no step changes.
EXTENDS Integers, FiniteSets
VARIABLES members, names, state, votes
vars == <<members, names, state, votes>>
Init == /\ members = {"a", "b", "c"}
        /\ names = {}
        /\ state = [m \in members |-> "started"]
        /\ votes = [m \in members \cup {"leader"} |-> 0]
All(s) == \A m \in members : state[m] = s
Vote(m) == /\ state[m] = "started"
           /\ \E s \in {"ready", "failed"} : state' = [state EXCEPT ![m] = s]
           /\ votes' = [votes EXCEPT !["leader"] = @ + 1]
           /\ UNCHANGED <<members, names>>
Decide == /\ votes["leader"] = Cardinality(members)
          /\ state' = [m \in members |-> IF All("ready") THEN "done" ELSE "stopped"]
          /\ votes' = [m \in members \cup {"leader"} |-> 0]
          /\ members' = members /\ UNCHANGED names
Restart == /\ ~\E m \in members : state[m] \in {"started", "ready", "failed"}
           /\ state' = [m \in members \ names |-> "started"]
           /\ UNCHANGED <<members, names, votes>>
Next == (\E m \in members : Vote(m)) \/ Decide \/ Restart
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Together == \/ \A m \in members : state[m] \in {"started", "ready", "failed"}
            \/ All("done") \/ All("stopped")
Decided == []<>(All("done") \/ All("stopped"))
====
