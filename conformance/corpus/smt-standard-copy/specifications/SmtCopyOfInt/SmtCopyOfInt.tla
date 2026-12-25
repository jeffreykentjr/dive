---- MODULE SmtCopyOfInt ----
\* A configured value for `Int` does not reach the copy `I!Int`.
EXTENDS Integers
I == INSTANCE Integers
VARIABLE x
Init == x = 3
Next == x' = x
Inv == x \notin I!Int
====
