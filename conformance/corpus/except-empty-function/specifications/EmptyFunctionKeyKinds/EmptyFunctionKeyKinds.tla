---- MODULE EmptyFunctionKeyKinds ----
\* Every kind of key, among them an untyped and a typed model value. The
\* last update never evaluates its right-hand side.
EXTENDS Naturals
CONSTANTS m, t
VARIABLES r, n
TypeOK == n \in 0..2
Init == r = [s \in {} |-> 0] /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ \E k \in 0..8 : r' =
             CASE k = 0 -> [r EXCEPT !.zz = 5]
               [] k = 1 -> [r EXCEPT ![TRUE] = 5]
               [] k = 2 -> [r EXCEPT ![1] = 5]
               [] k = 3 -> [r EXCEPT ![<<1, 2>>] = 5]
               [] k = 4 -> [r EXCEPT ![[a |-> 1]] = 5]
               [] k = 5 -> [r EXCEPT ![{1}] = 5]
               [] k = 6 -> [r EXCEPT ![m] = 5]
               [] k = 7 -> [r EXCEPT ![t] = 5]
               [] k = 8 -> [r EXCEPT !.a[t] = 1 \div 0]
Inv == n # 2
====
