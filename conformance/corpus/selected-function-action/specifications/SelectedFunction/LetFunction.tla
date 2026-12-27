---- MODULE LetFunction ----
\* A function that LET binds.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (LET f == [k \in 0..1 |-> \E q \in 0..1 : q <= x] IN f[1 - x]) /\ x' = 1 - x
Inv == x \in 0..2
====
