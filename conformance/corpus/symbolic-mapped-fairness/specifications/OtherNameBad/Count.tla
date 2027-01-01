---- MODULE Count ----
EXTENDS Integers
VARIABLE k
Init == k = 0
Step == k < 2 /\ k' = k + 1
Pick == k' \in {1, 2} /\ k # 2
Safe == Init /\ [][Step]_k
Weak == Safe /\ WF_k(Step)
Strong == Safe /\ SF_k(Step)
Choice == Init /\ [][Pick]_k /\ WF_k(Pick)
Fair == WF_k(Step)
Can == []<>(ENABLED Step)
====
