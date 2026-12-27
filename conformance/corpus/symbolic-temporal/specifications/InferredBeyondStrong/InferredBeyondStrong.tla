---- MODULE InferredBeyondStrong ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 1 /\ y = FALSE
Next == y' = ~y /\ x' = x
Out == ~y /\ x' = x + 1 /\ y' = TRUE
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Prop == SF_vars(Out)
====
