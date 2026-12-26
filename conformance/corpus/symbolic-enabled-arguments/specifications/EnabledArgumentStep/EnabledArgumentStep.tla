---- MODULE EnabledArgumentStep ----
EXTENDS Integers
(* Op(x') is ENABLED (x' = 1 /\ x' = 5), which is false, although the
   enclosing step has assigned 5 to x. *)
VARIABLES x, y
Op(p) == ENABLED (x' = 1 /\ p = 5)
Init == x = 0 /\ y = 0
Next == x' = 5 /\ ~Op(x') /\ y' = 1
Inv == y = 0
====
