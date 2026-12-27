---- MODULE EmptyFunctionKeyHolds ----
\* The twin of EmptyFunctionKey: the function stays empty in every state.
EXTENDS Naturals
VARIABLES r, n
TypeOK == n \in 0..2
Init == r = [s \in {} |-> 0] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ r' = [r EXCEPT !.zz = 5]
Inv == r = [s \in {} |-> 0]
====
