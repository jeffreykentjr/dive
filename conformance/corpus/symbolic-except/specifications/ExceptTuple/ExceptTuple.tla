---- MODULE ExceptTuple ----
EXTENDS Naturals
(* EXCEPT on a tuple and on a record held as whole values. *)
VARIABLES x, r
TypeOK == x \in {0, 1} \X {0, 1} /\ r \in [a : {0, 1}, b : {0, 1}]
Init == x = <<0, 0>> /\ r = [a |-> 0, b |-> 0]
Next == \/ x' = [x EXCEPT ![1] = 1] /\ UNCHANGED r
        \/ x' = [x EXCEPT ![2] = 1 - @] /\ UNCHANGED r
        \/ r' = [r EXCEPT !.a = 1 - @] /\ UNCHANGED x
        \/ x' = [x EXCEPT ![3] = 1] /\ UNCHANGED r
        \/ r' = [r EXCEPT !.c = 1] /\ UNCHANGED x
Inv == x[1] \in {0, 1}
====
