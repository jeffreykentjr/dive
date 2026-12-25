---- MODULE Chooser ----
EXTENDS Naturals, FiniteSets
VARIABLES todo, last, sum
Init == todo = {3, 1, 4, 5} /\ last = 0 /\ sum = 0
Least(S) == CHOOSE y \in S : \A z \in S : y <= z
Next == \/ /\ todo # {}
           /\ last' = Least(todo)
           /\ todo' = todo \ {Least(todo)}
           /\ sum' = sum + Least(todo)
        \/ /\ \E x \in todo : todo' = todo \ {x}
           /\ UNCHANGED <<last, sum>>
Small == sum <= 13
Counted == Cardinality(todo) <= 4
====
