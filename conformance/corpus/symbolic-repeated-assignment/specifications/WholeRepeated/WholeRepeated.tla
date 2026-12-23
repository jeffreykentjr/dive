---- MODULE WholeRepeated ----
EXTENDS Naturals
(* The same over a record layout, searched by whole values. *)
VARIABLES r, x, flag
TypeOK == r \in [i : {0, 1}] /\ x \in {0, 1}
Init == flag = 0 /\ TypeOK
Next == \/ x' = 1 /\ x' = x /\ UNCHANGED <<r>> /\ UNCHANGED <<flag>>
        \/ x' = 0 /\ x' = 1 /\ UNCHANGED <<r>> /\ UNCHANGED <<flag>>
        \/ UNCHANGED <<r, x>> /\ UNCHANGED <<x>> /\ UNCHANGED <<flag>>
Inv == x \in {0, 1}
====
