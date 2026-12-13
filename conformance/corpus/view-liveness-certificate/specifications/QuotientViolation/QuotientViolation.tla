---- MODULE QuotientViolation ----
\* A certified VIEW with real violations. x toggles while the dropped h
\* counts up without bound, so the full graph is infinite and the quotient has
\* two classes. Under Spec, Never's counterexample loops between the classes
\* and closes on a state with h = 2, which has the VIEW of the first; under
\* SpecNoFair, Toggles fails by stuttering in the first state.
EXTENDS Naturals
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\ h = 0
Next == x' = 1 - x /\ h' = h + 1
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
SpecNoFair == Init /\ [][Next]_vars
Never == []<>(x = 2)
Toggles == []<>(x = 1)
View == x
====
