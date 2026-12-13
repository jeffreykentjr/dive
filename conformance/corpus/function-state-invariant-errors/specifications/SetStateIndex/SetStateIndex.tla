---- MODULE SetStateIndex ----
\* A set-valued state variable stays outside the bounded invariant proof, so
\* Core refuses this error by name (#1769).
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = {0, 1}
Next == x' = (x + 1) % 4 /\ UNCHANGED s
Small == (CHOOSE y \in s : y >= x) \in s
====
