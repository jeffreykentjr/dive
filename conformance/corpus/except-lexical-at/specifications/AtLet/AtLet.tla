---- MODULE AtLet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
f == [i \in 1..2 |-> x + 10 * i]
g == [i \in 1..2 |-> x + i]
Other == [f EXCEPT ![1] = LET G(n) == @ + n IN [g EXCEPT ![2] = G(@)][2]][1]
         = f[1] + g[2]
====
