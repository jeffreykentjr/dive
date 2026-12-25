---- MODULE Record ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = [[a |-> [b |-> x]] EXCEPT !.a.b = @ + 1].a.b
Inv == x # 2
====
