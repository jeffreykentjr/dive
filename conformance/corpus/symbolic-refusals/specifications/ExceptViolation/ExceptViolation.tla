---- MODULE ExceptViolation ----
EXTENDS Naturals
(* The changed tuple component is the one named. *)
VARIABLE x
TypeOK == x \in {0, 1} \X {0, 1}
Init == x = <<0, 0>>
Next == \/ x' = [x EXCEPT ![1] = 1]
        \/ x' = [x EXCEPT ![2] = x[1]]
Inv == x # <<1, 1>>
====
