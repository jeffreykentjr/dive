---- MODULE LocalInstanceMiddle ----
EXTENDS Naturals, LocalMiddle
S == 2
VARIABLE x
Init == x = 0
Next == x' = (x + G) % 16
====
