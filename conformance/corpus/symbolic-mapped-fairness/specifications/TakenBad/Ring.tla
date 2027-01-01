---- MODULE Ring ----
EXTENDS Integers
VARIABLE h
Step == h' = (h + 1) % 3
Fair == WF_h(Step)
Spec == h = 0 /\ [][Step]_h /\ Fair
====
