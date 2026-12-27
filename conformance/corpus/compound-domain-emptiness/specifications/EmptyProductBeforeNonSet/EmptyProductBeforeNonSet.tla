---- MODULE EmptyProductBeforeNonSet ----
EXTENDS Naturals
VARIABLE x
Init == (x \in ({} \X 7)) \/ (x = 0)
Next == UNCHANGED x
Bad == x # x
====
