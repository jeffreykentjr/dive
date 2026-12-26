---- MODULE EnabledArgumentNoStep ----
EXTENDS Integers
(* The guard Op(x') is false, so there is no step. *)
VARIABLES x, y
Op(p) == ENABLED (x' = 1 /\ p = 5)
Init == x = 0 /\ y = 0
Next == x' = 5 /\ Op(x') /\ y' = 1
Inv == y = 0
====
