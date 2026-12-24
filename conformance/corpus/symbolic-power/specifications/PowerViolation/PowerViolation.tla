---- MODULE PowerViolation ----
EXTENDS Integers
(* The mutant: the invariant fails in the third state. *)
VARIABLES x, y
TypeOK == x \in 0..3 /\ y \in 1..8
Init == x = 0 /\ y = 1
Next == /\ x < 3
        /\ x' = x + 1
        /\ y' = 2 ^ x'
Inv == x ^ 2 < 4
====
