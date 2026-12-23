---- MODULE ExceptPastEndWhole ----
EXTENDS Naturals, Sequences
(* The same over a sequence held as whole tuple values. *)
VARIABLE q
TypeOK == q \in {<<>>, <<0>>, <<1>>, <<0, 0>>, <<0, 1>>, <<1, 0>>, <<1, 1>>}
Init == q = <<>>
Next == \/ Len(q) < 2 /\ q' = Append(q, 0)
        \/ q' = [q EXCEPT ![2] = 1]
        \/ q' = [q EXCEPT ![1] = 1 - @]
Inv == Len(q) <= 2
====
