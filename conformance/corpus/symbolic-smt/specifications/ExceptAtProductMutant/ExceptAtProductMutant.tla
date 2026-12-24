---- MODULE ExceptAtProductMutant ----
\* Mutant of ExceptAtProduct: the count steps by two and leaves its type.
EXTENDS Naturals
VARIABLES count, seen
Keys == {"a", "b"}
TypeOK == count \in [Keys -> 0..3] /\ seen \subseteq Keys \X (1..3)
Init == count = [k \in Keys |-> 0] /\ seen = {}
Next == \E k \in Keys :
          /\ count[k] < 3
          /\ count' = [count EXCEPT ![k] = @ + 2]
          /\ seen' = seen \cup {<<k, count[k] + 1>>}
Counted == /\ \A p \in seen : p[2] <= count[p[1]]
           /\ {count[p[1]] : p \in seen} \subseteq 1..4
====
