---- MODULE CopyBesideSubstitution ----
\* `Nat <- MyNat` replaces the root's `Nat` and leaves the copy.
EXTENDS Naturals
I == INSTANCE Naturals
MyNat == {0, 1}
VARIABLE x
TypeOK == x \in 0..5
Init == x = 3
Next == x' = x
Inv == /\ x \notin Nat
       /\ x \notin I!Nat
====
