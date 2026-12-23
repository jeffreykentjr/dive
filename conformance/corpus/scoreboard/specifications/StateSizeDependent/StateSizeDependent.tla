---- MODULE StateSizeDependent ----
EXTENDS Naturals
VARIABLES x, s
TypeInvariant == x \in 0..3 /\ s \in UNION {[0..n -> 0..3] : n \in 0..3} \cup {<<>>}
Init == x = 0 /\ s = [i \in {} |-> 0]
Next == x < 3 /\ x' = x + 1 /\ s' = [i \in 0..x |-> i]
Inv == x # 2
====
