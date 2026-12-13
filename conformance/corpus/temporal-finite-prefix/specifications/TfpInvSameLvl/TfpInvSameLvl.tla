---- MODULE TfpInvSameLvl ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {-5, 1}
        \/ x = -5 /\ x' = -6
        \/ x > 0 /\ x' = IF x < 8 THEN x + 1 ELSE x
        \/ x = -6 /\ x' = -7
        \/ x = -7 /\ x' = -7
Spec == Init /\ [][Next]_x
P == [](x = 1 => [](x = 1))
Inv == x # -7
====
