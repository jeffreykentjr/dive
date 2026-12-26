---- MODULE Abs ----
EXTENDS Naturals
VARIABLE v
Zero == v' = 0
One == v' = 1
Pair == v' = <<0, 0>>
WeakZero == WF_v(Zero)
StrongZero == SF_v(Zero)
WeakOne == WF_v(One)
WeakPair == WF_v(Pair)
====
