---- MODULE CopyKeepsInt ----
\* A value for `Int` does not reach the copy `I!Int`.
EXTENDS Integers
I == INSTANCE Integers
VARIABLE x
TypeOK == x \in 0..5
Init == x = 3
Next == x' = x
Inv == x \notin I!Int
====
