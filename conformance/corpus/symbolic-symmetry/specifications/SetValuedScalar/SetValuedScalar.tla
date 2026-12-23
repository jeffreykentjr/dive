---- MODULE SetValuedScalar ----
VARIABLE x
T == {{1}, {2}}
TypeOK == x \in T
Init == x \in T
Next == x' \in T
====
