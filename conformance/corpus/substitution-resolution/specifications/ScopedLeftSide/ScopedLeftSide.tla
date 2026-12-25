---- MODULE ScopedLeftSide ----
EXTENDS Naturals, ScopedLeftBase
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x + 2 \notin H
====
