---- MODULE OverrideInt ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in Int
Inv == x < 2
====
