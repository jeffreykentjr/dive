---- MODULE BitsInstanced ----
\* Bits is reached only through INSTANCE, so TLC evaluates the TLA+ body of
\* And, 99, and the invariant that expects the Java method's 3 fails.
EXTENDS Naturals
VARIABLE x
B == INSTANCE Bits
TypeInvariant == x \in 0..1
Init == x = 0
Next == UNCHANGED x
Inv == B!And(x + 7, 3, 0, 7) = 3
====
