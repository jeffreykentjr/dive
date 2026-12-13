---- MODULE Order ----
VARIABLE x
TypeInvariant == x \in {"a", "b", "c", "d"}
Init == x = "a"
Next == \/ x = "a" /\ x' = "b"
        \/ x = "a" /\ x' = "c"
        \/ x = "b" /\ x' = "d"
Safe == x # "d"
====
