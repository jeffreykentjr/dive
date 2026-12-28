---- MODULE TwoStrong ----
EXTENDS Integers
VARIABLES pc, a, b
vars == <<pc, a, b>>
TypeInvariant == pc \in 0..2 /\ a \in 0..1 /\ b \in 0..1
Init == pc = 0 /\ a = 0 /\ b = 0
Turn == pc' = (pc + 1) % 3 /\ UNCHANGED <<a, b>>
SetA == pc = 1 /\ a' = 1 /\ UNCHANGED <<pc, b>>
SetB == pc = 2 /\ a = 1 /\ b' = 1 /\ UNCHANGED <<pc, a>>
Next == Turn \/ SetA \/ SetB
Base == Init /\ [][Next]_vars /\ WF_vars(Turn)
Both == Base /\ SF_vars(SetA) /\ SF_vars(SetB)
OnlyB == Base /\ SF_vars(SetB)
Done == <>[](a = 1 /\ b = 1)
====
