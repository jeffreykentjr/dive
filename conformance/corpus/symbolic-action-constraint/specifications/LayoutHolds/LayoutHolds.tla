---- MODULE LayoutHolds ----
EXTENDS Integers
VARIABLE n
Init == n = 0
Next == n' = n + 1
Allow == n' <= 3
Small == n <= 4
====
