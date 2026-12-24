---- MODULE LocalInstanceRoot ----
EXTENDS Naturals
LOCAL INSTANCE LocalBase
S == 2
VARIABLE x
Init == x = 0
Next == x' = (x + Use) % 16
====
