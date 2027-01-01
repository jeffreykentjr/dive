---- MODULE Same ----
(* Few states are reached. The invariant a = b and the guard c = d each need a
   diagram of about 2^K nodes, and the states that satisfy both one of more
   than 2^(2K): the variables lie in the order a, c, b, d, so halfway through
   it has to know all of a and c. *)
EXTENDS Integers

CONSTANT K

VARIABLES a, c, b, d, mark

vars == <<a, c, b, d, mark>>

Rows == {[i \in 1..K |-> (i + k) % 2] : k \in 0..1}

Init ==
    /\ a \in Rows /\ b = a
    /\ c \in Rows /\ d \in Rows
    /\ mark = 0

Mark ==
    /\ c = d
    /\ mark = 0
    /\ mark' = 1
    /\ UNCHANGED <<a, b, c, d>>

Spec == Init /\ [][Mark]_vars /\ WF_vars(Mark)

Paired == a = b
Marked == c = d ~> mark = 1
AllMarked == <>(mark = 1)
====
