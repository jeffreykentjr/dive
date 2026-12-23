---- MODULE UnequalTuples ----
EXTENDS Naturals, FiniteSets
(* Tuples of different lengths are unequal whatever they hold. *)
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == /\ <<x>> # <<"a", "b">>
       /\ ~(<<x, x>> = <<"a">>)
       /\ Cardinality({<<x>>, <<"a", "b">>}) = 2
====
