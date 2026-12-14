---- MODULE StopDiameterInv ----
\* TLCGet("diameter") in simulation is the 1-based number of the trace being
\* generated, 0 while the initial states are checked: the invariant first
\* fails at the second state of trace 3.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == TLCGet("diameter") < 3
====
