---- MODULE ImpliedInitInner ----
VARIABLE x
Init == x = 0
Spec == Init /\ [][x' = x]_x
====
