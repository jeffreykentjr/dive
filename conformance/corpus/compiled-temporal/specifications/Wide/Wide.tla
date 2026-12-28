---- MODULE Wide ----
EXTENDS Integers
VARIABLES at, seen
vars == <<at, seen>>
Places == 0..35
TypeInvariant == at \in Places /\ seen \in [Places -> BOOLEAN]
Init == at = 0 /\ seen = [p \in Places |-> FALSE]
Move == at' = (at + 1) % 36 /\ seen' = [seen EXCEPT ![at] = TRUE]
Spec == Init /\ [][Move]_vars /\ WF_vars(Move)
Unfair == Init /\ [][Move]_vars
Last == <>[](seen[35])
====
