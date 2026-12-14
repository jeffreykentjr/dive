---- MODULE StopDiameterActionConstraint ----
\* TLCGet("diameter") in an ACTION_CONSTRAINT: every step of trace 3 is
\* excluded, so its initial state deadlocks there. Validating the deadlock
\* evaluates the action constraint with the trace number.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
AC == TLCGet("diameter") < 3
====
