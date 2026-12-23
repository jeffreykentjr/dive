---- MODULE ExceptPastEnd ----
EXTENDS Naturals, Sequences
(* EXCEPT past the end of a sequence leaves it unchanged. *)
VARIABLE q
Init == q = <<>>
Next == \/ Len(q) < 2 /\ q' = Append(q, 0)
        \/ q' = [q EXCEPT ![2] = 1]
        \/ q' = [q EXCEPT ![3] = 1]
Inv == Len(q) <= 2
====
