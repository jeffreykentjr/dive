---- MODULE TupleInProduct ----
\* As TupleAcrossLengths, against a product (#2168).
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == [[k \in (1..2) \X {"a"} |-> x] EXCEPT ![<<"a", "b">>] = 2] = [k \in (1..2) \X {"a"} |-> x]
====
