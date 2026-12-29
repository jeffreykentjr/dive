---- MODULE TCommitAssigned ----
\* TCommit where a prepared resource manager is marked committed at once. Every
\* guard is the one of TCommit.
EXTENDS Naturals
CONSTANT RM
VARIABLE rmState
TypeOK == rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
Init == rmState = [r \in RM |-> "working"]
canCommit == \A r \in RM : rmState[r] \in {"prepared", "committed"}
notCommitted == \A r \in RM : rmState[r] # "committed"
Prepare(r) == /\ rmState[r] = "working"
              /\ rmState' = [rmState EXCEPT ![r] = "committed"]
Decide(r) == \/ /\ rmState[r] = "prepared"
                /\ canCommit
                /\ rmState' = [rmState EXCEPT ![r] = "committed"]
             \/ /\ rmState[r] \in {"working", "prepared"}
                /\ notCommitted
                /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
Next == \E r \in RM : Prepare(r) \/ Decide(r)
Consistent == \A a, b \in RM : ~ /\ rmState[a] = "aborted"
                                 /\ rmState[b] = "committed"
====
