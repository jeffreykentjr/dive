---- MODULE EmptyString ----
EXTENDS Naturals, Sequences
(* A string is a tuple of characters. *)
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == "" = <<>>
====
