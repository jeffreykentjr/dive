---- MODULE FreePrimes ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\ h = 0
Next == x' = 1 - x /\ h' = (h + 1) % 3
B == x = 1 /\ x' = 0 /\ h = 2
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Weak == WF_h(B) => []<>(x = 2)
Constant == WF_<<h % 1>>(B) => []<>(x = 2)
====
