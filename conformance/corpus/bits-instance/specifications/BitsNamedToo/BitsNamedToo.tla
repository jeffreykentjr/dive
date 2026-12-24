---- MODULE BitsNamedToo ----
EXTENDS Naturals
INSTANCE Bits
B == INSTANCE Bits
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == And(x + 7, 3, 0, 7) <= 3 /\ B!And(x + 7, 3, 0, 7) <= 3
====
