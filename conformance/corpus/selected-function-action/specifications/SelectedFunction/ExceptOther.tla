---- MODULE ExceptOther ----
\* A function whose EXCEPT updates another index.
EXTENDS Integers
VARIABLE x
F == [a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x]]
Init == x = 0
Next == [F EXCEPT !.a[x] = TRUE].a[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
