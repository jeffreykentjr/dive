---- MODULE BitsViolated ----
\* Probe: the invariant fails only under the Java override. The
\* placeholder body (99) would satisfy it.
EXTENDS Integers, Bits
VARIABLE x
TypeOK == x \in -8..7
Init == x \in {-6, -1, 0, 5}
Next == x' \in {-6, -1, 0, 5}
Inv == (x & 7) # 5
====
