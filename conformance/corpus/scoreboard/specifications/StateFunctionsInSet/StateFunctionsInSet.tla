---- MODULE StateFunctionsInSet ----
EXTENDS Naturals
VARIABLES x, s
TypeInvariant == x \in 0..3 /\ s \subseteq [{0} -> 0..3]
Init == x = 0 /\ s = {}
Next == x < 3 /\ x' = x + 1 /\ s' = s \cup {[i \in {0} |-> x]}
Inv == x # 2
====
