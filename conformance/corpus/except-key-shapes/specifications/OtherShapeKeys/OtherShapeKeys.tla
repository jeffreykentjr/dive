---- MODULE OtherShapeKeys ----
\* A record key over tuples and <<>> over records (#2169).
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == /\ [[k \in {<<1, 2>>} |-> x] EXCEPT ![[a |-> 1]] = 2] = [k \in {<<1, 2>>} |-> x]
       /\ [[k \in {[a |-> 1]} |-> x] EXCEPT ![<<>>] = 2] = [k \in {[a |-> 1]} |-> x]
====
