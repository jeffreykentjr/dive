---- MODULE ArgumentOther ----
LOCAL INSTANCE Sequences
F(Op(_), s) == Op(s)
Other == <<F(Len, <<1, 2>>), Len(<<1>>)>>
====
