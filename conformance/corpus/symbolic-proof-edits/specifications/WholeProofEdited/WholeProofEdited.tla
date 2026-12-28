---- MODULE WholeProofEdited ----
\* WholeProof where the ready phase can also stay as it is.
VARIABLE r
TypeOK == r \in [phase : {"start", "ready", "bad", "unused"}]
Init == TypeOK /\ r = [phase |-> "start"]
Next == \/ r.phase = "start" /\ r' = [phase |-> "ready"]
        \/ r.phase = "ready" /\ r' = [phase |-> "start"]
        \/ r.phase = "ready" /\ r' = [phase |-> "ready"]
        \/ r.phase = "unused" /\ r' = [phase |-> "outside"]
Safety == r.phase # "bad"
====
