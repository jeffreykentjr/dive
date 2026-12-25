---- MODULE Countdown ----
(* A RECURSIVE action operator whose model deadlocks. *)
EXTENDS Naturals
VARIABLE x

RECURSIVE Step(_)
Step(k) == IF k = 0 THEN x < 2 /\ x' = x + 1 ELSE Step(k - 1)

Init == x = 0
Next == Step(2)
TypeInvariant == x \in 0..2
====
