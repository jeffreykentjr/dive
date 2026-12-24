---- MODULE SubsetOfNat ----
\* A set is inside `Nat` when each of its members is.
EXTENDS Integers, Sequences
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = (x + 1) % 4
Inv == /\ {x, x + 1} \subseteq Nat
       /\ {} \subseteq Nat
       /\ {x - 4} \subseteq Int
       /\ ~({x, x - 1} \subseteq Nat) <=> x = 0
       /\ {<<x>>, <<x, x>>} \subseteq Seq(Nat)
====
