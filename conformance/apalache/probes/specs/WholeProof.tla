---- MODULE WholeProof ----
VARIABLE
  \* @type: { phase: Str };
  r
TypeOK == r \in [phase : {"start", "ready", "bad", "unused"}]
Init == TypeOK /\ r = [phase |-> "start"]
Next == \/ r.phase = "start" /\ r' = [phase |-> "ready"]
        \/ r.phase = "ready" /\ r' = [phase |-> "start"]
        \/ r.phase = "unused" /\ r' = [phase |-> "outside"]
Safety == r.phase # "bad"
IndInit == TypeOK /\ Safety
====
