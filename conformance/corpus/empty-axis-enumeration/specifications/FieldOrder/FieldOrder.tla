---- MODULE FieldOrder ----
\* A record set whose empty field is named before the field that is not a set,
\* in the order of the module but not in the order of the alphabet (#2685).
EXTENDS Integers
VARIABLE x
Low == {k \in 0..2 : k < x}
Init == x = 0
Next == x < 1 /\ x' = x + 1

EmptyFirst == ~(\A q \in [z : Low, y : 7] : x = 1)
====
