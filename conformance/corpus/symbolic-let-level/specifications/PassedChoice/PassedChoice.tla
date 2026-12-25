---- MODULE PassedChoice ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y \in {0, 1}
P(Op(_)) == Op(1)
Ignore(Op(_)) == TRUE
F(a) == TRUE \/ a # y
G(a) == (\E v \in {1, 2} : TRUE) \/ a # y
Named == P(F)
Choice == P(LAMBDA a : (\E v \in {1, 2} : TRUE) \/ y # y)
Ignored == Ignore(G)
Later == P(LAMBDA a : TRUE \/ (\E v \in {1, 2} : FALSE) \/ a # y)
Wrapped == P(LAMBDA a : (LET q == TRUE IN \E v \in {1, 2} : q) \/ a # y)
Alias == P(G)
Through == Alias
Direct == G(1)
ReadsState == P(LAMBDA a : a # y \/ TRUE)
Step == x < 2 /\ x' = x + 1 /\ y' = 0
Other == x' = x /\ y' = 1 - y
NextNamed == (Named /\ Step) \/ Other
NextChoice == (Choice /\ Step) \/ Other
NextIgnored == (Ignored /\ Step) \/ Other
NextLater == (Later /\ Step) \/ Other
NextWrapped == (Wrapped /\ Step) \/ Other
NextThrough == (Through /\ Step) \/ Other
NextDirect == (Direct /\ Step) \/ Other
NextInline == (P(LAMBDA a : (\E v \in {1, 2} : TRUE) \/ y # y) /\ Step) \/ Other
NextState == (ReadsState /\ Step) \/ Other
TypeOK == x \in 0..2 /\ y \in 0..1
Inv == x < 2
====
