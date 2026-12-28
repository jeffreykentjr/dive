---- MODULE OperatorTable ----
EXTENDS Naturals
\* Constant operators whose values the configuration lists, as `Cost(a) = 1`.
CONSTANTS Nodes, Start, Cost(_), Link(_, _)
VARIABLES at, paid

Limit(n) == n + 1
Apply(F(_), n) == F(n)
Names(n) == {n}

Init == at = Start /\ paid = 0
Move(n) == /\ Link(at, n)
           /\ paid + Cost(n) <= Limit(4)
           /\ at' = n
           /\ paid' = paid + Apply(Cost, n)
Next == \E n \in Nodes : Move(n)

Bounded == paid <= 6
Low == paid < 3
Known == "x" \in Names(1) /\ Names(2) = {}
====
