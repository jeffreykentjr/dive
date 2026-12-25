---- MODULE ReplacementChoices ----
EXTENDS Naturals
VARIABLE x
CONSTANTS K, L
H == L
D == FALSE
Pick == \E i \in 1..3 : i < 3
Indexed == [k \in 0..2 |-> \E j \in 0..k : j <= k]
Single == \E b \in BOOLEAN : b
Wrapped == LET q == TRUE IN \E i \in 1..2 : q
Partial == \E i \in 1..2 : 1 \div (2-i) = 1
ViaLocal == LET a == \E i \in 1..2 : TRUE IN a
PickAt(k) == \E i \in 1..2 : i >= k
FailAt(k) == \E i \in 1..2 : (1 \div (2-i)) = k
Use(Op(_)) == Op(1)
ViaCall == PickAt(1)
ViaPassed == Use(PickAt)
ErrorPassed == Use(FailAt)
Init == x = 0
Step == x < 2 /\ x' = x + 1
NextK == K /\ Step
NextD == D /\ Step
NextAt == K[x] /\ Step
NextAtD == D[x] /\ Step
NextBoth == K[x] /\ Indexed[x] /\ Step
NextTwice == K /\ K /\ Step
NextLast == Step /\ K
NextAtLast == Step /\ K[x]
NextOr == ((TRUE /\ K) \/ TRUE) /\ Step
NextImplies == (x = 0 => (TRUE /\ K)) /\ Step
TypeOK == x \in 0..2
Inv == x < 2
====
