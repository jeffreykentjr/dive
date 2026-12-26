---- MODULE PassedFunction ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y \in {0, 1}
F(k) == TRUE \/ k = y
G(k) == k = y \/ TRUE
P(Op(_)) == Op(1)
Named == [k \in 0..1 |-> P(F)]
Inline == [k \in 0..1 |-> P(LAMBDA v : TRUE \/ v = y)]
ReadsState == [k \in 0..1 |-> P(G)]
Mixed == [k \in 0..1 |-> k = 0 /\ P(F)]
Step == x < 2 /\ x' = x + 1 /\ y' = y
Other == x' = x /\ y' = 1 - y
NextNamed == (Named[y] /\ Step) \/ Other
NextInline == (Inline[y] /\ Step) \/ Other
NextState == (ReadsState[y] /\ Step) \/ Other
NextMixed == (Mixed[y] /\ Step) \/ Other
TypeOK == x \in 0..2 /\ y \in 0..1
Inv == x < 2
====
