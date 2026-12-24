---- MODULE BitsArgument ----
EXTENDS Naturals
INSTANCE Bits
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
H(Op(_,_,_,_)) == Op(x + 7, 3, 0, 7)
Inv == H(And) <= 3
====
