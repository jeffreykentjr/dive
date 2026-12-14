---- MODULE StopDiameterNext ----
\* TLCGet("diameter") in the next-state relation: Next is disabled in
\* trace 3, so its initial state deadlocks there. Validating the deadlock
\* evaluates ENABLED Next with the trace number.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == TLCGet("diameter") < 3 /\ x' = 1 - x
====
