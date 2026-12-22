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
Guarded == \E i \in 1..3 : i = x \/ (i > x /\ FALSE) \/ [p \in 1..x |-> p][i] = 0
Inv == Exists /\ ForAll /\ Guarded
====
