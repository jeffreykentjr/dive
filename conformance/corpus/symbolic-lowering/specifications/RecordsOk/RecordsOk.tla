---- MODULE RecordsOk ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE r
Init == r \in [a : {1, 2}, b : BOOLEAN]
Next == r' = [r EXCEPT !.a = 3 - @, !.b = ~r.b]
Inv == r \in [a : {1, 2}, b : BOOLEAN]
====
