---- MODULE ExceptTupleStringKey ----
EXTENDS Naturals, Sequences
(* A tuple has no string key. *)
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == [<<x, 1>> EXCEPT !["a"] = 2] = <<x, 1>>
====
