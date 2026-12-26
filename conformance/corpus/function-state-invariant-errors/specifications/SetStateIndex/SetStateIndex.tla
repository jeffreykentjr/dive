---- MODULE SetStateIndex ----
\* CHOOSE has no witness at x = 2. The set in the state must be unchanged
\* for the invariant error word to replay (#1769, #2073).
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = {0, 1}
Next == x' = (x + 1) % 4 /\ UNCHANGED s
Small == (CHOOSE y \in s : y >= x) \in s
====
