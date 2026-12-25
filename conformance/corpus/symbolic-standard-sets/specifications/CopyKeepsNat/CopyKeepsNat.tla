---- MODULE CopyKeepsNat ----
\* A value for `Nat` does not reach the copy `I!Nat`.
EXTENDS Integers
I == INSTANCE Naturals
VARIABLE x
TypeOK == x \in 0..5
Init == x = 3
Next == x' = x
Inv == x \notin I!Nat
====
