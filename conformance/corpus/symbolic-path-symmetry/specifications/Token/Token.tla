---- MODULE Token ----
\* A token moves between interchangeable processes. SYMMETRY folds the states
\* into one, so TLC misses the violations of what names `First`, and reports
\* one of `AllReturn` that does not exist. Each X.cfg has a twin XReduced.cfg
\* with SYMMETRY.
EXTENDS TLC
CONSTANTS P, First
VARIABLE holder
TypeOK == holder \in P
Init == holder \in P
Next == \E p \in P \ {holder} : holder' = p
Spec == Init /\ [][Next]_holder /\ WF_holder(Next)
Fair == Init /\ [][Next]_holder /\ \A p \in P : SF_holder(Next /\ holder' = p)
Sym == Permutations(P)
\* Violated: the other two can pass the token between them.
FirstReturns == []<>(holder = First)
\* Holds under `Fair`.
AllReturn == \A p \in P : []<>(holder = p)
\* Violated by one step.
NeverFirst == [][holder' # First]_holder
\* Holds.
Moves == [][holder' # holder]_holder
\* Violated by an initial state.
NotFirst == holder # First
====
