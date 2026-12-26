---- MODULE InferredBeyondAbstract ----
EXTENDS Integers
VARIABLE v
Do == v' \in 0..2
Claim == v \in 0..2 /\ [][Do]_v /\ WF_v(Do)
====
