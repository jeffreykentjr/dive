---- MODULE ChainedSubstitution ----
EXTENDS Naturals, ChainedBase
E(a) == a + 4
H(a) == a
VARIABLE x
\* H has the body of B (2), and a use of B is E (5): 52 initial states.
Init == x \in 1..(Apply(H) + 10 * Apply(B))
Next == UNCHANGED x
====
