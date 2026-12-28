---- MODULE SelectedGuard ----
\* A part of a definition as the conclusion of an implication and as one arm
\* of a disjunction, after the step has assigned every variable: one test.
EXTENDS Naturals
VARIABLE x
Low == x # 3 /\ x >= 0
Init == x = 0
Implied == x' = x + 1 /\ (x' > 0 => Low!1)
Either == x' = x + 1 /\ (x = 7 \/ Low!1)
Inv == x < 3
====
