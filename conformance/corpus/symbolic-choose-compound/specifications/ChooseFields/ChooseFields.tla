---- MODULE ChooseFields ----
\* Records with two fields, ordered by field name and then by value.
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == /\ (CHOOSE r \in [a : 0..1, b : 0..1] : r.a + r.b = 1) = [a |-> 0, b |-> 1]
       /\ (CHOOSE r \in {[b |-> 0, a |-> 1], [b |-> 1, a |-> x]} : TRUE) = [a |-> x, b |-> 1]
====
