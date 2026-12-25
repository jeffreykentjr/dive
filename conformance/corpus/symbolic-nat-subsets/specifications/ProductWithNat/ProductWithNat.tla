---- MODULE ProductWithNat ----
\* Membership in a product is by component, and by arity.
EXTENDS Integers, Sequences
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = (x + 1) % 4
Pairs == Nat \X (0..3)
Inv == /\ <<x, x>> \in Nat \X Nat
       /\ <<x, x>> \in Pairs
       /\ <<x - 4, x>> \in Int \X Nat
       /\ <<x>> \notin Nat \X Nat
       /\ <<x, x, x>> \notin Nat \X Nat
       /\ <<x, x - 4>> \notin Nat \X Nat
       /\ {<<x, 1>>} \subseteq Nat \X Nat
====
