---- MODULE InstanceCopyScoped ----
\* A global entry for `Len` leaves `I!Len` alone. The count spells both.
EXTENDS Naturals, Sequences
M1(q) == 5
M2(q) == 3
I == INSTANCE Sequences
VARIABLE x
Init == x \in 1..(10 * Len(<<1>>) + I!Len(<<1>>))
Next == UNCHANGED x
====
