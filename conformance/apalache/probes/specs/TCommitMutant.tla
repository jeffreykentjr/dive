---- MODULE TCommitMutant ----
\* Mutant of TCommit: A resource manager may abort after another committed.
EXTENDS Naturals
CONSTANT
  \* @type: Set(Str);
  RM
VARIABLE
  \* @type: Str -> Str;
  rmState
TypeOK == rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
Init == rmState = [r \in RM |-> "working"]
canCommit == \A r \in RM : rmState[r] \in {"prepared", "committed"}
notCommitted == \A r \in RM : rmState[r] # "committed"
Prepare(r) == /\ rmState[r] = "working"
              /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
Decide(r) == \/ /\ rmState[r] = "prepared"
                /\ canCommit
                /\ rmState' = [rmState EXCEPT ![r] = "committed"]
             \/ /\ rmState[r] \in {"working", "prepared"}
                /\ TRUE
                /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
Next == \E r \in RM : Prepare(r) \/ Decide(r)
Consistent == \A a, b \in RM : ~ /\ rmState[a] = "aborted"
                                 /\ rmState[b] = "committed"
IndInit == TypeOK /\ Consistent
====
