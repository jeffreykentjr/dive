---- MODULE EmptyRecordBeforeNonSet ----
EXTENDS Naturals
VARIABLE x
Init == (x \in ([a : {}, b : 7])) \/ (x = 0)
Next == UNCHANGED x
Bad == x # x
====
