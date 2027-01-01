---- MODULE Guards ----
(* Mark stores 1 plus the number of positions where c and d differ. Init
   holds none of these values. The step needs a = b. One decision diagram for
   a = b has about 2^K nodes, and so has one for each count. A diagram for
   both has more than 2^(2K): the variables lie in the order a, c, b, d, so
   halfway through it has to know all of a and c. *)
EXTENDS Integers, FiniteSets

CONSTANTS K, Meet

VARIABLES a, c, b, d, mark

Rows == {[i \in 1..K |-> (i + k) % 2] : k \in 0..1}

Init ==
    /\ a \in Rows /\ b \in Rows /\ c \in Rows /\ d \in Rows
    /\ mark = 0
    /\ Meet \/ a # b \/ c # d

Mark ==
    /\ mark = 0
    /\ a = b
    /\ mark' = 1 + Cardinality({i \in 1..K : c[i] # d[i]})
    /\ UNCHANGED <<a, b, c, d>>

Next == Mark

Bounded == mark <= K + 1
NoneEqual == mark # 1
NoneOpposite == mark # K + 1
====
