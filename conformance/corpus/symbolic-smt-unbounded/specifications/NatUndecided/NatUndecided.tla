---- MODULE NatUndecided ----
\* The invariant is false at x = 2, because 0 is not above 2. TLC and Core
\* cannot enumerate Nat there, and neither can the replay of the solver's trace.
EXTENDS Naturals
VARIABLE x
Above == x < 2 \/ \A n \in Nat : n > x
Init == x = 0
Next == x' = x + 1
====
