---- MODULE Inferred ----
EXTENDS Integers
VARIABLES x, mode
vars == <<x, mode>>
Init == x = 0 /\ mode = "up"
Up == mode = "up" /\ x' = x + 1 /\ mode' = IF x = 4 THEN "down" ELSE "up"
Down == mode = "down" /\ x' = x - 1 /\ mode' = IF x = 1 THEN "up" ELSE "down"
Next == Up \/ Down
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Swings == []<>(x = 5) /\ (mode = "down" ~> x = 0)
Rests == <>[](x > 0)
====
