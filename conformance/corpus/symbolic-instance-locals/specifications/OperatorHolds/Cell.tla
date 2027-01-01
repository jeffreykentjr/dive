---- MODULE Cell ----
EXTENDS Integers, FiniteSets
VARIABLE c
Up == LET next == c + 1 IN c < 3 /\ c' = next
UpBy(k) == LET add(x) == c + x
               top == 3
           IN add(k) <= top /\ c' = add(k)
Deep(k) == LET twice(x) == LET y == x + c IN y * 2 + k IN twice(1)
Pick(S, P(_)) == {x \in S : P(x)}
Above(S) == Pick(S, LAMBDA x : x > c)
Can(k) == ENABLED UpBy(k)
Count(P(_)) == Cardinality({i \in 0..3 : P(i)})
Below == Count(LAMBDA i : i < c)
Mixed(k) == LET low == c < k
                pick(x) == IF low THEN x + c ELSE x - c
            IN [i \in 0..1 |-> pick(i)]
Weak == c = 0 /\ [][Up]_c /\ WF_c(Up)
====
