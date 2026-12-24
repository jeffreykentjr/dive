---- MODULE PowerNegative ----
EXTENDS Integers
(* A negative exponent: TLC stops. *)
VARIABLES x, y
TypeOK == x \in 0..3 /\ y \in 1..8
Init == x = 0 /\ y = 1
Next == /\ x < 3
        /\ x' = x + 1
        /\ y' = 2 ^ (x - 1)
Inv == x \in 0..3
====
