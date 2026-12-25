---- MODULE UnusedCopySubstitution ----
\* A scoped entry also reaches the copy of Op inside N(p), which nothing uses.
EXTENDS Naturals, TLC
INSTANCE UnusedCopySubstitutionTop
R == 30
VARIABLE x
Init == x = W
Next == x' = x
Inv == x # <<30, 1>>
====
