---- MODULE RecordConstant ----
\* A function in a record literal (#2505): TLC enumerates both disjuncts.
CONSTANTS Colors, A
VARIABLE x
Init == x = A
Next == [a |-> [i \in Colors |-> (TRUE \/ TRUE)]].a[A] /\ UNCHANGED x
Inv == x \in Colors
====
