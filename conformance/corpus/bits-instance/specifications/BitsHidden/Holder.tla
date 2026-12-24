---- MODULE Holder ----
EXTENDS Naturals
LOCAL INSTANCE Bits
Use(v) == And(v + 7, 3, 0, 7)
====
