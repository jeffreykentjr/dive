---- MODULE LetOperatorRoles ----
\* Actions that are LET operators applied with constant arguments: TLC splits
\* each application into its own action, evaluated in the operator's frame
\* inside the frames around it (#1757).
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next ==
  \/ LET Step(d) == x < 3 /\ x' = x + d /\ UNCHANGED y
     IN Step(1) \/ Step(2)
  \/ \E n \in {1, 2} :
       LET k == n + 1
           Wrap(v) == v % 4
           Jump(d) == y' = Wrap(y + d + k) /\ UNCHANGED x
       IN Jump(1)
Inv == x <= 4 /\ y <= 3
====
