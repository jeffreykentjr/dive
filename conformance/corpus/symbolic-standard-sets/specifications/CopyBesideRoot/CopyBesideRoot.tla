---- MODULE CopyBesideRoot ----
\* The root reads the configured `Nat` and the copy the naturals.
EXTENDS Naturals
I == INSTANCE Naturals
VARIABLE x
Has(S) == x \in S
TypeOK == x \in 0..5
Init == x = 3
Next == x' = x
Inv == /\ x \in I!Nat
       /\ x \notin Nat
       /\ ~Has(Nat)
       /\ \A y \in Nat : y < 2
====
