---- MODULE RefinesAbs ----
EXTENDS Integers
VARIABLES v, w
Turn == v' = 1 - v /\ UNCHANGED w
Other == w' = 1 - w /\ UNCHANGED v
Spec == v = 0 /\ w = 0 /\ [][Turn \/ Other]_<<v, w>> /\ WF_<<v, w>>(Turn)
====
