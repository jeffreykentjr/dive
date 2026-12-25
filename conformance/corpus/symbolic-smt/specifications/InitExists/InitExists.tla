---- MODULE InitExists ----
EXTENDS Naturals
VARIABLES n, k
Init == \E m \in 1..3 : n = m /\ k \in 0..m
Next == \/ k < n /\ k' = k + 1 /\ n' = n
        \/ k = n /\ k' = 0 /\ n' \in 1..3
InRange == k <= n
====
