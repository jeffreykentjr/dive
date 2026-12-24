---- MODULE BitsInstancedThrough ----
\* A module that EXTENDS Bits is itself only instantiated: the body, 99.
EXTENDS Naturals
VARIABLE x
I == INSTANCE BitsThrough WITH v <- x
TypeInvariant == x \in 0..1
Init == x = 0
Next == UNCHANGED x
Inv == I!F = 99
====
