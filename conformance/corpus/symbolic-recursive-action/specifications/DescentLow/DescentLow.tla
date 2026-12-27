---- MODULE DescentLow ----
(* Descent with an invariant that fails at x = 2.                           *)
EXTENDS Naturals
VARIABLE x

RECURSIVE Reset(_)
Reset(k) == IF k = 0 THEN x' = 0 ELSE Reset(k - 1)

Init == x = 0
Next == Reset(x) \/ (x < 2 /\ x' = x + 1)
TypeInvariant == x \in 0..2
Low == x < 2
====
