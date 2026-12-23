---- MODULE ExceptRecordIntKey ----
EXTENDS Naturals, Sequences
(* A record has no integer key. *)
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == [[a |-> x] EXCEPT ![1] = 2] = [a |-> x]
====
