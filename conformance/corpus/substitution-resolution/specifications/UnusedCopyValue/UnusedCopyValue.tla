---- MODULE UnusedCopyValue ----
\* A scoped entry also reaches the copy of Op inside N(p), which nothing uses.
EXTENDS Naturals, TLC
INSTANCE UnusedCopyValueTop
VARIABLE x
Init == x = W
Next == x' = x
Inv == x # <<22, 1>>
====
