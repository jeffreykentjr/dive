---- MODULE Shared ----
\* Fairness on an action of a named and an unnamed instance, and a predicate of
\* an instance read in the next-state relation.
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
X == INSTANCE Cell WITH f <- x
INSTANCE Cell WITH f <- y
TypeInvariant == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == \/ x' = 1 - x /\ y' = y
        \/ y' = 1 - y /\ x' = x
Base == Init /\ [][Next]_vars
Named == Base /\ WF_x(X!Flip)
Unnamed == Base /\ WF_y(Flip)
Weak == Base /\ WF_x(X!Flip /\ Zero)
Strong == Base /\ SF_x(X!Flip /\ Zero)
Read == Init /\ [][(X!Zero \/ x = 1) /\ Next]_vars /\ WF_vars(Next)
XLive == X!Live
YLive == Live
Either == []<>(x = 1 \/ y = 1)
Returns == []<>(y = 0) => []<>(x = 1)
====
