---- MODULE TupleAcrossLengths ----
\* TLA+ determines the key is outside the domain; TLC stops (#2168).
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == [[k \in {<<"a">>, <<"a", "b">>} |-> x] EXCEPT ![<<1, "a">>] = 2] = [k \in {<<"a">>, <<"a", "b">>} |-> x]
====
