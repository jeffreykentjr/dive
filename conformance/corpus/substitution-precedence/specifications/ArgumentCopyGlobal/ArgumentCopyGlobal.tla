---- MODULE ArgumentCopyGlobal ----
EXTENDS Naturals, Sequences, ArgumentOther
I == INSTANCE Sequences
N == INSTANCE Naturals
J == INSTANCE ArgumentGen WITH G <- Len
K == INSTANCE ArgumentGen WITH G <- I!Len
M1(q) == 7
MP(a, b) == 9
MC(a, b) == <<0>>
G2(Op(_, _), a, b) == Op(a, b)
\* The cfg replaces the root's Len, + and \o, applied or passed on. The
\* copies I!Len and N!+ keep their own meaning.
Values == <<F(Len, <<1, 2>>), Len(<<1>>), I!Len(<<1>>), F(I!Len, <<1, 2>>),
            J!Use, K!Use, G2(+, 1, 2), N!+(1, 2), G2(\o, <<1>>, <<2>>), Other>>
VARIABLE x
Init == x = Values
Next == UNCHANGED x
Inv == x = <<7, 7, 1, 2, 7, 2, 9, 3, <<0>>, <<2, 1>>>>
====
