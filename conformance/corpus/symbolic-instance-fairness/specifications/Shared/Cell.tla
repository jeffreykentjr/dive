---- MODULE Cell ----
EXTENDS Integers
VARIABLE f
Flip == f' = 1 - f
Zero == f = 0
Live == []<>(f = 1)
====
