---- MODULE OverrideBase ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..2
Init == x = 0
Next == \E n \in Nat : x' = n
====
