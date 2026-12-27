---- MODULE NatViolation ----
\* State 1 needs a formula over Nat and state 2 violates the invariant. TLC and
\* Core stop at state 1; the SMT strategy decides it and reports state 2.
EXTENDS Naturals
VARIABLE x
NotTwo == /\ x = 1 => \A n \in Nat : n + 1 >= x
          /\ x # 2
Init == x = 0
Next == x = 0 /\ x' \in {1, 2}
====
