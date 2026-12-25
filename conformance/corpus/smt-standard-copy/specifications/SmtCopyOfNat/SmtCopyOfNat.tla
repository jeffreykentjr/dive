---- MODULE SmtCopyOfNat ----
\* A configured value for `Nat` does not reach the copy `I!Nat`.
EXTENDS Naturals
I == INSTANCE Naturals
VARIABLE x
Init == x = 3
Next == x' = x
Inv == x \notin I!Nat
====
