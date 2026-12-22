---- MODULE TuplePattern ----
VARIABLE x
TypeOK == x \in [a : {0, 1}]
Init == TypeOK /\ x.a = 0
Next == \E <<v>> \in {0, 1} : x' = [a |-> v]
====
