---- MODULE Starts ----
\* Init assigns variables through operator parameters and LET values.
EXTENDS Naturals
VARIABLES x, y, z
Is(v, n) == v = n
Zero(v) == Is(v, 0)
Small(v) == v \in 0..1
Both(v, w) == Small(v) /\ w = v + 1
Init == Zero(x) /\ Both(y, z) /\ Is(y + z, 2 * y + 1)
\* The second conjunct tests what the first one assigned.
Tested == Small(x) /\ Is(x, 1) /\ (LET w == y IN w = x) /\ Zero(z)
\* Unused stands for a variable no conjunct before it assigns.
Keep(v, unused) == Zero(v)
Late == Keep(x, y) /\ Small(y) /\ Zero(z)
Next == x' = (x + y + 1) % 3 /\ UNCHANGED <<y, z>>
TypeOK == x \in 0..2 /\ y \in 0..2 /\ z \in 0..2
Apart == z # 1 \/ y = 0
Below == x < 2
====
