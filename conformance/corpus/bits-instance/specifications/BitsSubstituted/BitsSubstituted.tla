---- MODULE BitsSubstituted ----
EXTENDS Naturals
INSTANCE Bits
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
D(a, b, c, d) == 99
Inv == D(x + 7, 3, 0, 7) <= 3
====
