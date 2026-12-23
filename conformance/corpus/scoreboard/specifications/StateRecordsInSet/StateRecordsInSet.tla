---- MODULE StateRecordsInSet ----
EXTENDS Naturals
VARIABLES x, s
TypeInvariant == x \in 0..3 /\ s \subseteq [v : SUBSET (0..3)]
Init == x = 0 /\ s = {}
Next == x < 3 /\ x' = x + 1 /\ s' = s \cup {[v |-> {x}]}
Inv == x # 2
====
