---- MODULE ValueOverScoped ----
EXTENDS Naturals
VARIABLE x
C == 1
B == 3
Init == x = 0
Next == x < C /\ x' = x + 1
====
