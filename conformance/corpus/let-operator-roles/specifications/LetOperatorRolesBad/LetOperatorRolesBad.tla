---- MODULE LetOperatorRolesBad ----
\* A violation reached through actions that are LET operators applied with
\* constant arguments, one reading a bound variable around it (#1757).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next ==
  \E n \in {1, 2} :
    LET Add(d) == x' = x + d + n
    IN Add(0) \/ Add(1)
Inv == x < 5
====
