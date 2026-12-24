---- MODULE Power ----
EXTENDS Integers
(* `^` on a state-dependent base and exponent. *)
VARIABLES x, y
TypeOK == x \in 0..3 /\ y \in 1..8
Init == x = 0 /\ y = 1
Next == /\ x < 3
        /\ x' = x + 1
        /\ y' = 2 ^ x'
Inv == /\ y = 2 ^ x
       /\ x ^ 1 = x
       /\ (0 - 1) ^ x \in {1, 0 - 1}
       /\ 1 ^ x = 1
       /\ 0 ^ (x + 1) = 0
       /\ (x + 1) ^ 0 = 1
====
