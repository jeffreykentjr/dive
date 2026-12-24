---- MODULE QuantifierStops ----
EXTENDS Naturals
(* A quantifier stops at the binding that decides it. *)
VARIABLE x
TypeOK == x \in 1..3
Init == x = 1
Next == x < 3 /\ x' = x + 1
One == [p \in {1} |-> 0]
Exists == \E i \in 1..3 : i = 1 \/ One[i] = 1
ForAll == ~(\A i \in 1..3 : i = 2 /\ One[i] = 0)
Guarded == \E i \in 1..3 : i = x \/ (i > x /\ One[i] = 1)
(* The order is TLC's: members ascending, the first variable fastest. *)
Descending == \E i \in {10, 9} : i = 9 \/ One[i] = 1
TwoVariables == \E i \in 1..2, j \in 1..2 :
    (i = 2 /\ j = 1) \/ (i = 1 /\ j = 2 /\ One[5] = 1)
Inv == Exists /\ ForAll /\ Guarded /\ Descending /\ TwoVariables
====
