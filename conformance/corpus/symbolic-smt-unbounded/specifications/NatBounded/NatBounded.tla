---- MODULE NatBounded ----
\* At x = 1 the invariant quantifies over all of Nat. TLC and Core stop there
\* because they cannot enumerate it; the SMT strategy decides the formula.
EXTENDS Naturals
VARIABLE x
Bounded == x = 0 \/ \A n \in Nat : n + 1 >= x
Init == x = 0
Next == x' = 1 - x
====
