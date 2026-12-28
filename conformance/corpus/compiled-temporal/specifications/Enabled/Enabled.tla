---- MODULE Enabled ----
EXTENDS Integers
VARIABLES x, on
vars == <<x, on>>
TypeInvariant == x \in 0..2 /\ on \in BOOLEAN
Init == x = 0 /\ on = TRUE
Count == on /\ x' = (x + 1) % 3 /\ UNCHANGED on
Stop == x = 2 /\ on' = FALSE /\ UNCHANGED x
Next == Count \/ Stop
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Ready == [](on => ENABLED <<Count>>_vars)
Always == []<>(ENABLED <<Count>>_vars)
====
