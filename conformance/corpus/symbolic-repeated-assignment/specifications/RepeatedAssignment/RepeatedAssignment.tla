---- MODULE RepeatedAssignment ----
EXTENDS Naturals
(* A second assignment of a primed variable is a test. *)
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..1
Init == x = 0 /\ x \in {0, 1} /\ y = 0
Next == \/ x' = 1 - y /\ x' = 1 /\ y' = 1 - y
        \/ x' = (x + 1) % 3 /\ x' \in {1, 2} /\ y' = y
        \/ x' = 2 /\ UNCHANGED <<y, x>>
        \/ y' = y /\ x' = x /\ UNCHANGED <<x, y>>
Inv == x # 3
====
