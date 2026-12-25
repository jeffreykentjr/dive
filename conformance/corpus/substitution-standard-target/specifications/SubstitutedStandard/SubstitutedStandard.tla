---- MODULE SubstitutedStandard ----
EXTENDS Naturals, Sequences
I == INSTANCE Sequences
E(s) == 7
Plus(a, b) == 9
Fives == {5}
H(s) == 0
P(a, b) == 0
S == 0
F(Op(_), s) == Op(s)
VARIABLE x
\* H, P and S keep the built-in meaning of the operator they name; uses of
\* that operator, in every copy, read the module-scoped entry.
Init == x = <<H(<<1>>), F(H, <<1>>), Len(<<1>>), I!Len(<<1>>),
              P(1, 2), 1 + 2, 7 \in S, Nat>>
Next == UNCHANGED x
Inv == x = <<1, 1, 7, 7, 3, 9, TRUE, {5}>>
====
